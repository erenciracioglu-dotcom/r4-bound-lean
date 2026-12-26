module

public import FourTermBound.DVDNInverse

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DN
variable {n : ℕ} {τ : ℝ} {δ : Fin n → ℝ}

attribute [local irreducible] K E B P T
variable {p : ℕ} {I : Box}

variable {A : RealSquare n} {X Y : Draw n}

lemma round_center {v u : ℝ} (hv : 0 < v) :
    |v*(⌊u/v⌋:ℝ)-u| < v := by
  have hs := (le_div_iff₀' hv).mp (Int.floor_le (u/v))
  have ht := (div_lt_iff₀' hv).mp (Int.lt_floor_add_one (u/v))
  rw [abs_lt]
  constructor <;> linarith only [hv,hs,ht]

theorem nonempty (ht : 0 < τ) (hp : ∀ i, 0 < δ i) (hm : ∀ i, δ i ≤ jitter τ n) :
    ∃ X Y, Inside τ (τ/4) δ X Y := by
  refine ⟨fun i j => ⌊(if i = j then τ/4 else 0)/δ i⌋,0,?_⟩
  intro i j
  exact ⟨(round_center (hp i)).trans_le (hm i),by simpa using jitter_pos (n:=n) ht⟩

theorem nonempty_at_scale (hb : 100 ≤ B p) (hn : (I.n:ℝ) ≤ B p)
    (hl : I.Long (K p^10)) :
    ∃ X Y, Inside (tau (B p)) (tau (B p)/4) (mesh p I) X Y := by
  apply nonempty (exp_pos _) (mesh_pos p I)
  intro i
  have h₀ : (1:ℝ) ≤ I.n := by exact_mod_cast (show 1 ≤ I.n by have := i.isLt;omega)
  exact (le_mul_of_one_le_left (mesh_pos _ _ _).le h₀).trans (mesh_fits hb hn hl i)

lemma Inside.admissible (h : Inside τ (τ/4) δ X Y) : Admissible τ δ X Y :=
  fun i j => ⟨(h i j).1.le,(h i j).2.le⟩

lemma linear_cost {a : ℕ} {r : ℝ} {x y : Fin a → ℝ} (hy : ∀ j, |y j| ≤ r) :
    |∑ j, x j * y j| ≤ (∑ j, |x j|)*r := by
  apply (abs_sum_le_sum_abs _ _).trans
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hy i) (abs_nonneg _)

/-- Includes the half-step extensions in the normalized coordinates. -/
lemma Narrow.displacement (h : Narrow τ A) (ht : 0 < τ) (i : Fin n)
    {β θ : Fin 32 → ℝ} {s : Fin n → ℝ}
    (he : ∀ j, |β j| ≤ 2*jitter τ n)
    (hs : ∀ j, |s j| ≤ 2) (hθ : ∀ j, |θ j| ≤ 2) :
    |A.mulVec s i + ∑ j, β j * θ j| ≤ 3*τ/4 := by
  have hg := (linear_cost (x:=A i) hs).trans
    (mul_le_mul_of_nonneg_right (h.row ht i) (by norm_num))
  have hb := sum_le_sum (s:=univ) fun j _ => he j
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hb
  have ha := (linear_cost (x:=β) hθ).trans (mul_le_mul_of_nonneg_right hb (by norm_num))
  have h₁ : (32:ℝ)*(2*jitter τ n) ≤ τ/500 := by
    rw [← jitter_total τ n]
    exact mul_le_mul_of_nonneg_right (by linarith only [Nat.cast_nonneg (α:=ℝ) n])
      (by have := jitter_pos (n:=n) ht;positivity)
  norm_num only [Nat.cast_ofNat] at ha
  apply (abs_add_le _ _).trans
  change |∑ j, A i j*s j| + _ ≤ _
  linarith only [ha,hg,h₁,ht]

end DN
end FourTerm
