module

public import FourTermBound.DVSeriesBounds
public import FourTermBound.DVLargeIndex

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Cubes
namespace Series
open DM Cubes.Count
variable {j n l m q L : ℕ} {a b h t N S R : ℝ}
variable {ν : Pos j → ℝ} {s t' : Finset (Col j)} {f g : Col j → ℂ}
variable {A D : ℝ} {M : ℕ}

variable {B : Block j l} {r : Test j l} {x : Pos j → ℤ}

variable {I : Box} {V : Progressions I.n}

lemma choices_present (V : Progressions n) (i : Fin n) (j : ℕ) :
    (choices j (V.axis i)).Nonempty := Fintype.piFinset_nonempty.mp (Count.present j V) i

lemma wide (h : DI.Slice b I V) (hj : j ≤ 3) (hb : 100 ≤ b) (ha : b ≤ a)
    (i : Fin I.n) (hi : I.H i = L) : Wide (choices j (V.axis i)) L a := by
  subst L
  have hh := slice_long h (e:=fun _ : Fin 1 => i) (fun _ => rfl)
  refine ⟨choices_present _ _ _,choices_pool (h.at_axis i) j,?_⟩
  apply (hh.ratio hb (I.pos i) hj 0).trans
  exact mul_le_mul_of_nonneg_right (exp_monotone (by linarith)) (Nat.cast_nonneg _)

lemma base_bound (h : DI.Slice b I V) (i : Fin I.n) (hi : (I.H i:ℝ) ≤ S)
    (u : Col j) (hu : u ∈ choices j (V.axis i)) (k : Var j) : |(u k:ℝ)| ≤ S :=
  (pool_bound (choices_pool (h.at_axis i) j hu) k).trans hi

lemma sizes (ht : 100 ≤ t) (ha : t ≤ a) (hN : exp (5*t) ≤ N) (hl : (l:ℝ) ≤ exp t)
    (he : L = ⌊exp (-t)*N⌋₊) :
    1 ≤ N^2 ∧ N^2 ≤ exp (4*a)*(L:ℝ)^2 ∧ l*(L:ℝ)^2 ≤ N^2 := by
  subst L
  have hn := (one_le_exp (by linarith : 0 ≤ 5*t)).trans hN
  have hl' := mul_le_mul_of_nonneg_left hN (exp_pos (-t)).le
  rw [← exp_add] at hl'
  have hp : 1 ≤ exp (-t)*N := (one_le_exp (by linarith)).trans hl'
  have hu := Nat.floor_le (zero_le_one.trans hp)
  have hd := Nat.lt_floor_add_one (exp (-t)*N)
  have hh : 1 ≤ (⌊exp (-t)*N⌋₊:ℝ) := by exact_mod_cast (Nat.le_floor (show ((1:ℕ):ℝ) ≤ exp (-t)*N by simpa using hp))
  have he' : N ≤ exp (2*a)*(⌊exp (-t)*N⌋₊:ℝ) := by
    have h₁ : exp (-t)*N ≤ exp (2*a-t)*(⌊exp (-t)*N⌋₊:ℝ) := by
      have hk : 2 ≤ exp (2*a-t) := by linarith only [ht,ha,add_one_le_exp (2*a-t)]
      nlinarith only [hd,hh,mul_le_mul_of_nonneg_right hk (zero_le_one.trans hh)]
    rw [sub_eq_neg_add,exp_add,mul_assoc] at h₁
    exact (mul_le_mul_iff_right₀ (exp_pos (-t))).mp h₁
  refine ⟨one_le_pow₀ hn,?_,?_⟩
  · have H := pow_le_pow_left₀ (zero_le_one.trans hn) he' 2
    rw [mul_pow,← exp_nat_mul] at H
    simpa only [Nat.cast_ofNat,show 2*(2*a) = 4*a by ring] using H
  apply (mul_le_mul hl (pow_le_pow_left₀ (Nat.cast_nonneg _) hu 2)
    (sq_nonneg _) (exp_pos _).le).trans
  rw [mul_pow,← mul_assoc,← exp_nat_mul,← exp_add]
  exact mul_le_of_le_one_left (sq_nonneg _) (exp_le_one_iff.mpr (by push_cast; linarith))

end Series
end Cubes
end FourTerm
