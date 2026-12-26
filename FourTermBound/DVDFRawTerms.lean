module

public import FourTermBound.DVDFRetained

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DF.Tensor
open Function
variable {α β δ κ Ω Ξ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq δ]
  [Fintype β] {a d : Ω → ℝ} {b : Ξ → ℝ} {B c C D : ℝ} {k : ℕ}

namespace Link
variable {P : Link Ω Ξ β α δ}

variable {u v M t : ℝ}

lemma fee_sum (hc : 0 ≤ c) (ht : c ≤ 1/2) (r : ℕ) :
    ∑ j ∈ range r, c^(j+1) ≤ 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ']
    simp only [Nat.zero_add,pow_one]
    have hw (j : ℕ) : c^(j+1+1) = c*c^(j+1) := pow_succ' _ _
    simp_rw [hw,← mul_sum]
    linarith only [mul_le_of_le_one_right hc ih,ht]

theorem Fits.raw (h : Fits P B) (ha : mass P.m a ≤ exp (B^2)) (hb : mass P.n b ≤ exp (B^2))
    (ha' : ∀ x ∈ P.m.atoms, 0 ≤ a x ∧ a x ≤ C) (hb' : ∀ x ∈ P.n.atoms, 0 ≤ b x ∧ b x ≤ D)
    (ht : C*mass P.m a + exp (-(B^19)/2) + (D*mass P.n b + exp (-(B^19)/2)) ≤ 2*t)
    (hp : 0 ≤ t) : |P.rest a b| ≤ t := by
  have hB := h.site.large
  have h2 : (B^16)⁻¹ ≤ 1/2 := by
    rw [one_div]
    apply inv_anti₀ (by norm_num)
    exact (show 2 ≤ B by linarith only [hB]).trans
      (le_self_pow₀ (by linarith only [hB]) (by decide))
  apply (P.rest_abs a b).trans
  apply le_trans _ (mul_le_of_le_one_left hp (fee_sum (by positivity) h2 P.r))
  rw [sum_mul]
  apply sum_le_sum
  intro j hj
  have hk : (Fintype.card (Fin (j+1)):ℝ) ≤ 2*B^16 := by
    rw [Fintype.card_fin]
    exact (Nat.cast_le.mpr (show j+1 ≤ P.r from mem_range.mp hj)).trans h.size
  apply (high_pair h.site h.path hk P.z P.y h.more h.more' ha hb ha' hb'
    (by positivity) h.gain (h.inj _) (h.unique _)).trans
  rw [Fintype.card_fin]
  linarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ ((B^16)⁻¹)^(j+1) by positivity)]

lemma tiny (hb : 100 ≤ B) : exp (-(B^19)/2) ≤ exp (-(10*B)) := by
  have hh := pow_le_pow_right₀ (show 1 ≤ B by linarith only [hb]) (by decide : (2:ℕ) ≤ 19)
  rw [exp_le_exp]
  nlinarith only [hb,hh]

lemma mass_scale_le {Ω : Type} {m : Measure Ω} {a : Ω → ℝ} (ha : mass m a ≤ C)
    (D : ℝ) (hd : 0 ≤ D) : mass m (fun x => D*a x) ≤ D*C := by
  rw [weight_move]
  exact mul_le_mul_of_nonneg_left ha hd

lemma scaled_unit {Ω : Type} {m : Measure Ω} {a : Ω → ℝ}
    (ha : ∀ x ∈ m.atoms, 0 ≤ a x ∧ a x ≤ 1) (D : ℝ) (hd : 0 ≤ D) (x) (hx : x ∈ m.atoms) :
    0 ≤ D*a x ∧ D*a x ≤ D :=
  ⟨mul_nonneg hd (ha x hx).1,mul_le_of_le_one_right hd (ha x hx).2⟩

end Link
end DF.Tensor
end FourTerm
