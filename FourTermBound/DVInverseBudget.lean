module

public import FourTermBound.DVInverseSize

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DI.Sample
variable {I J : Box} {n m N : ℕ} {f : Pt I.n → ℝ} {a c b t : ℝ}

variable {ε : ℝ} {U : Fin I.n → ℕ} {V : Slopes I.n J.n} {P : Path I.n J.n}

variable {C D : ℕ} {z α β : ℝ} {A : Item}
open Cover


variable (h : Ready D c)

include h
lemma Ready.base_le (n : ℕ) (t : ℝ) : 1000000 ≤ base D n t :=
  (show 1000000 ≤ (D:ℝ) by exact_mod_cast h.size).trans (from_data h.size n t).1

lemma Ready.setup (n : ℕ) (t : ℝ) :
    1000000 ≤ scaleAt D n t ∧ (D:ℝ) ≤ scaleAt D n t ∧ (n:ℝ) ≤ scaleAt D n t := by
  obtain ⟨hd,ht⟩ := from_data h.size n t
  have hh := h.base_le n t
  have he : base D n t ≤ scaleAt D n t :=
    le_self_pow₀ (by linarith only [hh]) (by decide)
  exact ⟨hh.trans he,hd.trans he,le_trans (by linarith only [ht,complexity_lower t]) he⟩

lemma Ready.price (n : ℕ) (ht : 0 < t) (ha : t/2 ≤ α) :
    exp (-(scaleAt D n t/4)) ≤ c*α := by
  have hh := h.base_le n t
  obtain ⟨hd,hu⟩ := from_data h.size n t
  have he : -(scaleAt D n t/4) ≤ -(D:ℝ)+ -complexity t := by
    unfold scaleAt
    linarith only [hd,hu,cost_bound (by linarith only [hh] : 100 ≤ base D n t),
      Nat.cast_nonneg (α:=ℝ) n]
  apply (exp_monotone he).trans
  rw [exp_add]
  exact mul_le_mul h.reserve (from_mean ht ha) (exp_pos _).le ((exp_pos _).le.trans h.reserve)

omit h in
lemma extra (hb : 1000000 ≤ b) : 200*b ≤ b^8 := by
  have ht : 1 ≤ b := by linarith only [hb]
  linarith only [pow_le_pow_right₀ ht (by decide : (2:ℕ) ≤ 8),
    mul_le_mul_of_nonneg_right (show 200 ≤ b by linarith only [hb]) (zero_le_one.trans ht)]

lemma Ready.box (hb : 1000000 ≤ b) (hD : (D:ℝ) ≤ b)
    (hi : I.Long ((b^5000000)^8)) :
    ∃ (J : Box) (N : ℕ), Sides J N ∧ (∀ j, D ≤ J.H j) ∧
      b^5000000 ≤ log N ∧ I.Long (100*log N) := by
  have hh : b ≤ b^5000000 := le_self_pow₀ (by linarith only [hb]) (by decide)
  let L := ⌈exp (b^5000000)⌉₊
  obtain ⟨hl,hl',hu⟩ := size_bounds ((h.sides.trans hD).trans hh)
  have hd : (D:ℝ) ≤ L :=
    (hD.trans hh).trans ((by linarith only [add_one_le_exp (b^5000000)] :
      b^5000000 ≤ exp (b^5000000)).trans (Nat.le_ceil _))
  refine ⟨parameters L,span L,build hl,fun j => (Nat.cast_le.mp hd).trans (wide L j),hl',?_⟩
  intro i
  linarith only [hu,extra (hb.trans hh),hi i]

end DI.Sample
end FourTerm
