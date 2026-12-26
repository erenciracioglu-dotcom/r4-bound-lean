module

public import FourTermBound.DVCXProfile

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


/-- The chart comparison used at the end of DT §3, in normalized
coordinates. The output integral here is over Lebesgue measure. -/
def OutputComparison (O : Outputs S) : Prop :=
  ∀ D : Vec O.a → ℝ, (∀ y, 0 ≤ D y) → (∀ y, D y ≤ 2*exp (B p^12)) →
    Lip D (exp (E p)) → Integrable D volume → (∫ y, D y) ≤ exp (-(B p^80)/3) →
      RealSection.SiteBound O D

namespace Readout
variable {R : RealSection O} (W : Readout R M)

def Slow : Prop := ∀ e ∈ R.used M, Lip (W.contrast e) (exp (E p))

def SmallShifts : Prop :=
  ShiftControl R.law R.out W.Q (radius (B p)) (exp (-(B p^80)/3))

/-- DT (5) with the exact finite family of external arguments in DR (2). -/
theorem integrated (hK : Disintegrates R.law R.out R.fiber) (hl : W.Slow)
    (hs : W.SmallShifts) :
    ∃ D : Vec O.a → ℝ, (∀ y, 0 ≤ D y) ∧ (∀ y, D y ≤ 2*exp (B p^12)) ∧
      Lip D (exp (E p)) ∧ Integrable D volume ∧ (∫ y, D y) ≤ exp (-(B p^80)/3) ∧
      R.Compares M W.A D := by
  let _ := R.prob
  have ht : W.variation.JointBound (exp (-(B p^80)/3)) :=
    ShiftControl.joint hs (exp_pos _) hK W.measurable
  obtain ⟨D,h₀,h₁,h₂,h₃,h₄,h⟩ := W.variation.envelope (R.used M) W.contrast
    (C:=2*exp (B p^12)) (L:=exp (E p)) (by positivity) (exp_pos _).le
    (fun e he => W.profile hK e (hl e he)) ht
  exact ⟨D,h₀,h₁,h₂,h₃,h₄,W.compares hK h⟩

theorem reduce (hK : Disintegrates R.law R.out R.fiber) (hl : W.Slow)
    (hs : W.SmallShifts) (hc : OutputComparison O) (ht : Strips S)
    (hf : ∀ i ∈ I.sites, |f i| ≤ 1)
    (hg : threshold (B p) S.μ / 5 ≤ forecast M f (R.original M)) : BeforeReal M f := by
  obtain ⟨D,h₀,h₁,h₂,h₃,h₄,h⟩ := W.integrated hK hl hs
  exact ⟨hf,ht,R,W.A,D,hg,W.regular hK,h₀,h,hc D h₀ h₁ h₂ h₃ h₄⟩

end Readout

/-- A forecast still using the closed interval indicators and the original
real output measures, together with the named analytic inputs for DT §2-3. -/
def BeforeTransport (M : Modular O) (f : Pt I.n → ℝ) : Prop :=
  (∀ i ∈ I.sites, |f i| ≤ 1) ∧ Strips S ∧ OutputComparison O ∧
  ∃ (R : RealSection O) (W : Readout R M),
    threshold (B p) S.μ / 5 ≤ forecast M f (R.original M) ∧
    Disintegrates R.law R.out R.fiber ∧ W.Slow ∧ W.SmallShifts

end DT
end FourTerm
