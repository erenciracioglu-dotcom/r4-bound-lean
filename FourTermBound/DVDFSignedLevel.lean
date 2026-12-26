module

public import FourTermBound.DVDFProper
public import FourTermBound.DVDFProductMass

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

theorem signed_level (hn : Normal μ) (h : Centered μ F) (hs : Proper μ F R)
    (hk : 0 < Fintype.card κ) (hq : 0 < q) (he : Even q)
    (hr : 1 ≤ R) (hR : 12 * ((q*Fintype.card κ:ℕ):ℝ) ≤ R^2)
    (hc : Close μ ν X (q*Fintype.card κ) ε) (hf : Slots F L)
    (hε : ((Fintype.card β:ℝ)^(q*Fintype.card κ))*(ε*L^q) ≤ 1)
    (hw : ∀ z ∈ ν.atoms, |a z| ≤ 4^q) (ha : mass ν (fun x => |a x|) ≤ 1)
    (hz : κ → β × α)
    (hu : sectionSum μ F univ hz ≤ mass ν (fun x => a x*polynomial F (X x))) (z : β → α) :
    sectionSum μ F univ hz ≤ (R^(2*Fintype.card κ))^2 := by
  let U := √(sectionSum μ F univ hz)
  have hp := sq_sqrt (show 0 ≤ sectionSum μ F univ hz from positive _ (fun w => sq_nonneg _) _)
  apply le_trans hp.symm.le
  apply pow_le_pow_left₀ (sqrt_nonneg _)
  change U ≤ _
  by_contra! bad
  have h1 : 1 ≤ U := (one_le_pow₀ hr).trans bad.le
  have hh := closed_sections hs hr (sqrt_nonneg _) hz hp.symm
  rw [max_eq_left bad.le] at hh
  let D := ((q*Fintype.card κ:ℕ):ℝ)^Fintype.card κ
  have hd : 1 ≤ D := one_le_pow₀ (by exact_mod_cast Nat.succ_le_of_lt (Nat.mul_pos hq hk))
  have hm : mass ν (fun x => |polynomial F (X x)|^q) ≤ (D*U)^q + 1 := by
    have hx (x : ℝ) : |x|^q = x^q := by rw [← abs_pow,abs_of_nonneg (he.pow_nonneg x)]
    simp_rw [hx]
    have ht := (le_abs_self _).trans ((hc.power hf z).trans hε)
    have h0 := moment hn h hh (sqrt_nonneg _) q z
    unfold D U
    linarith only [ht,h0]
  have hm' := (le_abs_self _).trans (abs_mass ν (fun x => a x*polynomial F (X x)))
  simp only [abs_mul] at hm'
  have hv : U^2 ≤ 12*(D*U) := hp.le.trans (hu.trans (hm'.trans
    (power_sum hq he (one_le_mul_of_one_le_of_one_le hd h1)
      (fun x hx => ⟨abs_nonneg _,hw x hx⟩) ha hm)))
  apply bad.not_ge
  apply le_trans _ (scale_cost hk hR)
  apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le h1)
  rw [mul_assoc]
  exact (sq U).symm.le.trans hv

end DF.Tensor
end FourTerm
