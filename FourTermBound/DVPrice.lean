module

public import FourTermBound.DVTransfer

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


open Grid Smoothing Local
attribute [local irreducible] B T P
namespace DT
variable {x b : ℝ} {a p d m k : ℕ} {w : ℝ} {I : Box} {U : Fiber I d}

lemma price_pow {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ exp b) (ha : (a:ℝ) ≤ x) (hb : 0 ≤ b) :
    c^a ≤ exp (x*b) := by
  apply (pow_le_pow_left₀ hc hc' _).trans
  rw [← exp_nat_mul,exp_le_exp]
  exact mul_le_mul_of_nonneg_right ha hb

variable {S : Setup p w U m k} {O : Outputs S}

lemma Outputs.mass_price (O : Outputs S) (hd : (d:ℝ) ≤ B p) :
    massFactor O.N ≤ exp (B p*(10*B p)) := by
  have hh := O.dims
  have ho := (Nat.cast_le.mpr (by omega : O.o ≤ d)).trans hd
  have hn := (Nat.cast_nonneg d).trans hd
  apply (prod_mono univ O.N (fun _ => exp (10*B p)) (fun i => (O.small i).1.le)
    (fun i => (O.small i).2)).trans
  rw [prod_const,card_univ,Fintype.card_fin]
  exact price_pow (exp_pos _).le le_rfl ho (by positivity)

lemma price_exp (hx : 100 ≤ x) :
    exp (x*x) * exp (x*x^200) * exp (x^13) * exp (x*x^80) * exp (x*(10*x)) ≤
      exp (x^202) := by
  have h₀ : 1 ≤ x := by linarith only [hx]
  rw [← exp_add,← exp_add,← exp_add,← exp_add,exp_le_exp,mul_left_comm x 10,← pow_succ',← pow_succ',← sq]
  change x^2 + x^201 + x^13 + x^81 + 10*x^2 ≤ x^202
  linarith only [power_step hx (by decide : 201 < 202),one_le_pow₀ h₀ (n:=201),
    pow_le_pow_right₀ h₀ (by decide : 2 ≤ 201),
    pow_le_pow_right₀ h₀ (by decide : 13 ≤ 201),
    pow_le_pow_right₀ h₀ (by decide : 81 ≤ 201)]

theorem Term.price_bound (F : Term O) (hx : 100 ≤ B p) (hd : (d:ℝ) ≤ B p)
    (hn : (I.n:ℝ) ≤ B p) : 0 ≤ F.price ∧ F.price ≤ exp (B p^202) := by
  have h' := O.dims
  have ha : (O.a:ℝ) ≤ B p := (Nat.cast_le.mpr (by omega : O.a ≤ d)).trans hd
  have h₀ : 0 ≤ B p := by linarith only [hx]
  have hr : 0 < radius (B p) := exp_pos _
  have hm := factor_pos (fun i => (O.small i).1)
  have ht := F.det_cap.1
  have he : (radius (B p))⁻¹ = exp (B p^80) := by rw [radius,exp_neg,inv_inv]
  unfold price
  refine ⟨by positivity,?_⟩
  apply le_trans _ (price_exp hx)
  gcongr
  · exact price_pow (Nat.cast_nonneg _) S.big.step hn h₀
  · exact price_pow (Nat.cast_nonneg _) F.small ha (by positivity)
  · exact F.det_cap.2
  · exact price_pow (by positivity) he.le ha (by positivity)
  · exact O.mass_price hd

end DT
end FourTerm
