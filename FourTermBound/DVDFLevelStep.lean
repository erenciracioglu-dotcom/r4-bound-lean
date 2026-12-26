module

public import FourTermBound.DVDFMomentTransfer

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DF.Tensor
open Function
variable {α β κ γ : Type} [Fintype β] [DecidableEq β] [Fintype κ] [DecidableEq κ]
  {μ : β → Measure α} {F : (κ → β × α) → ℝ} {M : ℝ} {z : β → α}

variable {q k : ℕ} {L U R ε : ℝ} {Ω : Type} {ν : Measure Ω} {a : Ω → ℝ} {X : Ω → β → α}

lemma scale_cost (hk : 0 < k) (hR : 12 * ((q*k:ℕ):ℝ) ≤ R^2) :
    12 * ((q*k:ℕ):ℝ)^k ≤ R^(2*k) := by
  rw [pow_mul]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hR k)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) hk.ne') (by positivity)

/-- Inductive step in DF (5). The section bound includes the full tensor,
whose norm U is still unknown. The comparison law is only needed through kq slots. -/
theorem level_step (hn : Normal μ) (h : Centered μ F)
    (hs : SectionCap μ F (max U (R^(2*Fintype.card κ))))
    (hk : 0 < Fintype.card κ) (hq : 0 < q) (he : Even q)
    (hr : 1 ≤ R) (hR : 12 * ((q*Fintype.card κ:ℕ):ℝ) ≤ R^2)
    (hc : Close μ ν X (q*Fintype.card κ) ε) (hf : Slots F L)
    (hε : ((Fintype.card β:ℝ)^(q*Fintype.card κ))*(ε*L^q) ≤ 1)
    (hw : ∀ z ∈ ν.atoms, 0 ≤ a z ∧ a z ≤ 4^q) (ha : mass ν a ≤ 1)
    (hu : U^2 ≤ mass ν (fun x => a x*polynomial F (X x))) (z : β → α) :
    U ≤ R^(2*Fintype.card κ) := by
  by_contra! bad
  have h1 := (one_le_pow₀ hr (n:=2*Fintype.card κ)).trans bad.le
  have hp := zero_lt_one.trans_le h1
  rw [max_eq_left bad.le] at hs
  let D := ((q*Fintype.card κ:ℕ):ℝ)^Fintype.card κ
  have hd : 1 ≤ D := one_le_pow₀ (by exact_mod_cast Nat.succ_le_of_lt (Nat.mul_pos hq hk))
  have hm : mass ν (fun x => polynomial F (X x)^q) ≤ (D*U)^q + 1 := by
    have hh := (le_abs_self _).trans ((hc.power hf z).trans hε)
    linarith only [hh,moment hn h hs hp.le q z]
  have hv := hu.trans (power_sum hq he (one_le_mul_of_one_le_of_one_le hd h1) hw ha hm)
  apply bad.not_ge
  apply le_trans _ (scale_cost hk hR)
  apply le_of_mul_le_mul_right _ hp
  rw [mul_assoc]
  exact (sq U).symm.le.trans hv

end DF.Tensor
end FourTerm
