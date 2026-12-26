module

public import FourTermBound.DVRealEmpty

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing

namespace DT

variable {p d m k : ℕ} {w : ℝ} {I : Box} {U : Fiber I d} {S : Setup p w U m k}
    {O : Outputs S}

/-- DT §2-3 input with the real comparison error and the two chart estimates
still explicit. The score here has the original spatial indicators. -/
def BeforeReal (M : Modular O) (f : Pt I.n → ℝ) : Prop :=
  (∀ i ∈ I.sites, |f i| ≤ 1) ∧ Strips S ∧
  ∃ (R : RealSection O) (A : Fin k → Vec O.a) (D : Vec O.a → ℝ),
    threshold (B p) S.μ / 5 ≤ forecast M f (R.original M) ∧
    Regular M R.law (R.adjusted M A) ∧ (∀ y, 0 ≤ D y) ∧
    R.Compares M A D ∧ RealSection.SiteBound O D

end DT

def ToReal (C : ℕ) (c δ : ℝ) : Prop :=
  ∀ (p : ℕ) (w t : ℝ) (I : Box) (f : Pt I.n → ℝ) (d : ℕ) (U : Fiber I d),
    Call p C δ w t I f U →
    ∃ (m k : ℕ) (S : DT.Setup p w U m k) (O : DT.Outputs S) (M : DT.Modular O),
      GroupSize C t m k ∧ DT.BeforeReal M (fun i => f i-(1+c)*t)

variable {C : ℕ} {c δ : ℝ}

theorem ToReal.mod (h : ToReal C c δ) : ToMod C c δ := by
  intro p w t I f d U call
  obtain ⟨m,k,S,O,M,hg,hf,hs,R,A,D,h,hr,hD,hc,hb⟩ := h _ _ _ _ _ _ _ call
  exact ⟨m,k,S,O,M,hg,R.reduce M A D (M.suitable call hg) call.forecast.large
    call.dimension call.capacity hf h hs hr hD hc hb⟩

theorem before_real_conditional (hC : 100000 ≤ C) (hc : 0 < c) (hc' : c ≤ 1/4)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (forward : ToReal C c δ) : Claim :=
  before_mod_conditional hC hc hc' hδ hδ' forward.mod

end FourTerm
