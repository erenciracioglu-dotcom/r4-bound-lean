module

public import FourTermBound.DVPrice
public import FourTermBound.DVFiniteLaw

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


open Grid Smoothing
attribute [local irreducible] B T P
namespace DT
variable {x μ w : ℝ} {p d m k : ℕ} {I : Box} {U : Fiber I d} {S : Setup p w U m k}

def threshold (x μ : ℝ) := μ * exp (-(x^5))

lemma adjusted_budget (hx : 100 ≤ x) (hμ : 0 < μ) :
    exp (x^202) * (μ * exp (-(x^210))) < threshold x μ / 10 := by
  rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 10),threshold,mul_left_comm,mul_assoc]
  apply mul_lt_mul_of_pos_left _ hμ
  rw [← exp_add]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (show 10 ≤ exp 9 by linarith only [add_one_le_exp 9]) (exp_pos _).le)
  rw [← exp_add,exp_lt_exp]
  have h₀ : 1 ≤ x := by linarith only [hx]
  linarith only [power_step hx (by decide : 202 < 210),one_le_pow₀ h₀ (n:=202),
    pow_le_pow_right₀ h₀ (by decide : 5 ≤ 202)]

/-- Finite positive average after the three replacements in DT. This uses
the actual h^n, G^a, pivot, tent and omitted-axis factors, before choosing
any of the auxiliary labels. The allowance 1/10 leaves room from 1/8
for finite quadrature of the integrated score. -/
def Adjusted (O : Outputs S) (f : Pt I.n → ℝ) : Prop :=
  ∃ (α : Type) (Q : Rule α) (F : α → Term O),
    threshold (B p) S.μ / 10 ≤ Q.apply (fun i => (F i).price * (F i).score f)

theorem Adjusted.select {O : Outputs S} {f : Pt I.n → ℝ} (h : Adjusted O f)
    (hx : 100 ≤ B p) (hd : (d:ℝ) ≤ B p) (hn : (I.n:ℝ) ≤ B p) : GatedScore S f := by
  obtain ⟨α,Q,F,hF⟩ := h
  have ht := (adjusted_budget hx S.μ_pos).trans_le hF
  obtain ⟨i,_,hi⟩ := Q.weighted_select (f:=fun i => (F i).score f)
    (mul_pos S.μ_pos (exp_pos _)).le (exp_pos _).le
    (fun i _ => (F i).price_bound hx hd hn) ht
  exact (F i).restore f hx hd hi.le

end DT

def ToAdjusted (C : ℕ) (c δ : ℝ) : Prop :=
  ∀ (p : ℕ) (w t : ℝ) (I : Box) (f : Pt I.n → ℝ) (d : ℕ) (U : Fiber I d),
    Call p C δ w t I f U →
    ∃ (d₀ k₀ : ℕ) (S : DT.Setup p w U d₀ k₀) (O : DT.Outputs S),
      GroupSize C t d₀ k₀ ∧ DT.Adjusted O (fun i => f i-(1+c)*t)

variable {C : ℕ} {c δ : ℝ}

theorem ToAdjusted.toGate (h : ToAdjusted C c δ) : ToGate C c δ := by
  intro p w t I f d U call
  obtain ⟨d₀,k₀,S,O,hg,hs⟩ := h _ _ _ _ _ _ _ call
  exact ⟨d₀,k₀,S,hg,hs.select call.forecast.large call.capacity
    ((Nat.cast_le.mpr (Nat.le_add_right I.n d)).trans call.combined)⟩

theorem adjusted_conditional (hC : 100000 ≤ C) (hc : 0 < c) (hc' : c ≤ 1/4)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (forward : ToAdjusted C c δ) : Claim :=
  gate_conditional hC hc hc' hδ hδ' forward.toGate

end FourTerm
