module

public import FourTermBound.DVDFFiberSums
public import FourTermBound.DVDFModuli
public import FourTermBound.DVDFPeriodRange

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

open DF.Fourier
variable {Z : Pt n → ℂ}

variable [Fintype β] {g : Finset β → ℝ} {f : (Pt n → ℂ) → ℝ}

open Tensor.Link

def Spans (L : β → ℕ) (B : ℝ) :=
  ∀ q ∈ periods L B, ∃ t : Finset β, t.card ≤ ⌈B^16⌉₊ ∧ q ∣ period L t

lemma System.keeps (h : System L) (hs : Spans L B) (n : ℕ) :
    frequencies n (periods L B) =
      (spectrum n (period L univ)).filter
        (fun Z => labelsOf L Z ∈ shortSets univ ⌈B^16⌉₊) := by
  ext Z
  rw [frequencies,mem_biUnion,mem_filter,mem_short]
  constructor
  · rintro ⟨q,hq,hZ⟩
    obtain ⟨t,ht,hd⟩ := hs q hq
    have hz := (mem_spectrum (listed_pos h hq)).mp hZ
    have H := h.spectral.mp ((hz.lift (h.period_pos t) hd).complete)
    exact ⟨H.1,subset_univ _,(card_le_card H.2).trans ht⟩
  rintro ⟨hz,_,ht⟩
  exact ⟨period L (labelsOf L Z),listed L ht,h.spectral.mpr ⟨hz,Subset.refl _⟩⟩

lemma System.truncate (h : System L) (hs : Spans L B)
    (he : ∀ t : Finset β, ∑ u ∈ t.powerset, g u = ∑ Z ∈ spectrum n (period L t), f Z) :
    ∑ t ∈ shortSets univ ⌈B^16⌉₊, g t =
      ∑ Z ∈ frequencies n (periods L B), f Z := by
  rw [h.keeps hs]
  exact h.resolve he _

lemma basic_spans (hb : 100 ≤ B) : Spans (powers (ceiling B)) B :=
  fun _ hq => period_range hb hq

end DF.Residues
end FourTerm
