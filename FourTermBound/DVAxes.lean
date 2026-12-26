module

public import FourTermBound.DVPositiveForecast

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local MeasureTheory
attribute [local irreducible] B P T rank E
namespace DT
variable {p d m k C : ℕ} {w t δ : ℝ} {I : Box} {U : Fiber I d} {S : Setup p w U m k}
    {O : Outputs S} {M : Modular O} {f : Pt I.n → ℝ}

open CX

def BeforeAxes (M : Modular O) (f : Pt I.n → ℝ) : Prop :=
  U.W.mem S.b ∧ Nonempty (DL.Axes O) ∧
  ∃ W : RawReal O, ∀ h : RealSize p O.a,
    threshold (B p) S.μ / 5 ≤ forecast M f ((W.real h).original M) ∧
    Nonempty (Outer (W.real h) M)

end DT

def ToAxes (C : ℕ) (c δ : ℝ) : Prop :=
  ∀ (p : ℕ) (w t : ℝ) (I : Box) (f : Pt I.n → ℝ) (d : ℕ) (U : Fiber I d),
    Call p C δ w t I f U →
    ∃ (m k : ℕ) (S : DT.Setup p w U m k) (O : DT.Outputs S) (M : DT.Modular O),
      GroupSize C t m k ∧ DT.BeforeAxes M (fun i => f i-(1+c)*t)

variable {C : ℕ} {c δ : ℝ}

theorem ToAxes.centered (h : ToAxes C c δ) (hc : 0 < c) : ToCentered C c δ := by
  intro p w t I f d U call
  obtain ⟨m,k,S,O,M,hg,ht,⟨A⟩,W,hw⟩ := h _ _ _ _ _ _ _ call
  have hh := DT.enough_pairs call O hg
  have hs : 0 < DT.threshold (B p) S.μ / 5 :=
    div_pos (mul_pos S.μ_pos (exp_pos _)) (by norm_num)
  have hf := DT.signed_from_forecast (M:=M) (R:=W.real hh) call hc (hs.trans_le (hw hh).1)
  exact ⟨m,k,S,O,M,hg,hf,ht,(A.motion call).output call,W,hw⟩

theorem axes_conditional (hC : 100000 ≤ C) (hc : 0 < c) (hc' : c ≤ 1/4)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (forward : ToAxes C c δ) : Claim :=
  centered_conditional hC hc hc' hδ hδ' (forward.centered hc)

end FourTerm
