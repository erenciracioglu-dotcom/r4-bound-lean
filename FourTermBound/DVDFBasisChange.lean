module

public import FourTermBound.DVDFIdentify
public import FourTermBound.DVDFOnlyIdentity

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing DQ
namespace DF.Residues
variable {β : Type} [DecidableEq β] {n m D q r : ℕ} {x z p o : Pt n}
  {t u s : Finset β} {i : β} {w y : β → Pt n} {L : β → ℕ} {B b : ℝ}

open Tensor Tensor.Peel DE.Branch DI DI.Sample
variable {V : Progressions n} {a d : Pt n → ℝ} {l c v : ℝ}

attribute [local irreducible] npowRec

open DI.Sample
variable [Fintype β] {U : Fin n → ℕ} {S : Progressions m} {M : Finset ℕ}
  {φ : Slopes n m → Pt n → ℝ}


open DF.Fourier DF.Translate
open scoped ComplexConjugate
variable {Z : Pt n → ℂ} {A : DI.Sample.Path n m} {R : Slopes n m}

open Tensor.Link

theorem System.identifies (h : System L) (hs : Spans L B)
    (U : Fin n → ℕ) (S : Progressions m) (hv : V.step = 1) :
    Identifies L B U S V (periods L B) := by
  intro a φ
  let P := sampler L B U S V
  have hh : Lists P := canonical _ rfl
  rw [hh.evaluate]
  change perCell U S V (periods L B) a φ =
    Tensor.mass (uniform (choices m U ×ˢ V.box.sites)) (fun A =>
      test V φ A * Tensor.mass (uniform V.box.sites) (fun z =>
        weight V a z * ∑ t ∈ shortSets univ ⌈B^16⌉₊, P.inside t (P.X z) (P.Y A)))
  simp only [P,h.short_sum hs,unif]
  rw [avg_pair,perCell]
  apply avg.congr
  intro R _
  rw [real_avg V]
  apply avg.congr
  intro x _
  rw [kept_local (fun _ => listed_pos h) hv]
  rfl

theorem verified_formula : Formula := by
  intro n m U S V B hb hv
  exact (basic _).identifies (basic_spans (by linarith only [hb])) U S hv

theorem verified_arithmetic (D : ℕ) : Arithmetic D := verified_formula.arithmetic D

end DF.Residues
end FourTerm
