module

public import FourTermBound.DVDFSpikeHit
public import FourTermBound.DVDFShortSpectrum
public import FourTermBound.DVDFHitProduct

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

lemma System.full_sum (h : System L) (B : ℝ) (S : Progressions m)
    (U : Fin n → ℕ) (V : Progressions n) (A : DI.Sample.Path n m) (z : Pt n)
    (t : Finset β) :
    ∑ u ∈ t.powerset, (sampler L B U S V).inside u
      ((sampler L B U S V).X z) ((sampler L B U S V).Y A) =
        ∑ Z ∈ spectrum n (period L t), value S A z Z := by
  rw [← density_sum,h.exact_sum,density]
  exact prod_congr rfl fun i _ => h.row_eval i B S U V A z

theorem System.short_sum (h : System L) (hs : Spans L B) (S : Progressions m)
    (U : Fin n → ℕ) (V : Progressions n) (A : DI.Sample.Path n m) (z : Pt n) :
    ∑ t ∈ shortSets univ ⌈B^16⌉₊, (sampler L B U S V).inside t
      ((sampler L B U S V).X z) ((sampler L B U S V).Y A) =
        ∑ Z ∈ frequencies n (periods L B), value S A z Z :=
  h.truncate hs (h.full_sum B S U V A z)

end DF.Residues
end FourTerm
