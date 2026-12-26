module

public import FourTermBound.DVBeforeReal
public import FourTermBound.DVCXKernel

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local MeasureTheory
attribute [local irreducible] B P T rank
namespace DT
variable {p d m k C : ℕ} {w t δ : ℝ} {I : Box} {U : Fiber I d} {S : Setup p w U m k}
    {O : Outputs S} {M : Modular O} {f : Pt I.n → ℝ}


abbrev Fixed (M : Modular O) := Pt I.n × Pt S.s × Pt S.n × Pt M.D.m

namespace RealSection
variable (R : RealSection O) (M : Modular O)

def used : Finset (Fixed M) :=
  (I.sites ×ˢ S.J.support ×ˢ S.V.support ×ˢ M.D.inputs.support).filter fun x =>
    S.active x.1 ∧ O.omitted x.1 ∧ R.walls.valid (normalized I x.1)

lemma mem_used (i : Pt I.n) (hi : i ∈ I.sites) (ha : S.active i) (ho : O.omitted i)
    (hw : R.walls.valid (normalized I i)) (u : Pt S.s) (hu : u ∈ S.J.support)
    (v : Pt S.n) (hv : v ∈ S.V.support) (r : Pt M.D.m) (hr : r ∈ M.D.inputs.support) :
    (i,u,v,r) ∈ R.used M :=
  mem_filter.mpr ⟨mem_product.mpr ⟨hi,mem_product.mpr ⟨hu,mem_product.mpr ⟨hv,hr⟩⟩⟩,ha,ho,hw⟩

/-- One test for each choice of the external parameters. The identity
encodes the central correction, with y still an arbitrary output. -/
def Reads {b : ℕ} (A : Fin k → Vec O.a) (Q : Vec R.ℓ → Vec b)
    (e : Fixed M) (F : CX.Trial O.a b) :=
  ∀ y z, F (y,Q z) = R.test M e.1 e.2.1 e.2.2.1 e.2.2.2 z (mat A (y - R.out z))

lemma read_before {b : ℕ} (A : Fin k → Vec O.a) (Q : Vec R.ℓ → Vec b)
    (e : Fixed M) (F : CX.Trial O.a b) (hf : R.Reads M A Q e F)
    (hK : CX.Disintegrates R.law R.out R.fiber) :
    CX.rawTrial R.fiber Q F (O.real e.1) = R.raw M e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  apply integral_congr_ae
  apply (hK.on_output _).mono
  intro z hz
  have h0 : mat A (0 : Vec O.a) = 0 := by funext i; simp [mat]
  dsimp only
  rw [hf _ _,hz,sub_self,h0]

lemma read_after {b : ℕ} (A : Fin k → Vec O.a) (Q : Vec R.ℓ → Vec b)
    (e : Fixed M) (F : CX.Trial O.a b) (hf : R.Reads M A Q e F) :
    CX.smoothTrial R.law R.out Q (radius (B p)) F (O.real e.1) =
      mix M R.law (R.adjusted M A) e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  unfold CX.smoothTrial
  unfold Reads at hf
  simp_rw [hf]
  rfl

end RealSection
end DT
end FourTerm
