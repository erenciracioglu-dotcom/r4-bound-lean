module

public import FourTermBound.DVDGTranspose

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open scoped ComplexConjugate
namespace DG
variable {G : Type} [AddCommGroup G] [Fintype G]



variable {α β : Type} {s : Finset α} {t : Finset β} {v : β → α → G} {δ L ε : ℝ}

namespace Pairing
variable {C : Pairing G} {f : G → ℂ}

def intensity (C : Pairing G) (f : G → ℂ) (ξ : G) :=
  avg univ fun h => ‖C.coeff (diff f h) ξ‖^2

lemma mass (C : Pairing G) (f : G → ℂ) :
    ∑ ξ, C.intensity f ξ = (power f)^2 := by
  unfold intensity
  rw [← total_derivative,avg.commute_sum]
  exact avg.congr (fun h _ => (C.parseval _).symm)

omit [Fintype G] in
lemma directions (C : Pairing G) (s : Finset α) (t : Finset β) (v : β → α → G) (ξ : G) :
    avg t (fun z => C.weight s (v z) ξ) =
      DG.differences s t v (fun x => (C.χ ξ x).re) := by
  simp only [C.differences,DG.differences]
  rw [avg.commute]
  exact avg.congr fun _ _ => avg.commute _ _ _

lemma mean_power (C : Pairing G) (s : Finset α) (t : Finset β) (v : β → α → G) (f : G → ℂ) :
    avg univ (fun h => avg t fun z => power (smooth s (v z) (diff f h))) =
      ∑ ξ, C.intensity f ξ * DG.differences s t v (fun x => (C.χ ξ x).re) := by
  simp only [C.power_smooth,← avg.commute_sum,avg.mul,C.directions,avg.mul_right,intensity]

theorem flat_derivative (hv : Spread s t v δ L) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hf : C.Flat f ε) (hp : power f ≤ 1) :
    avg univ (fun h => avg t fun z => power (smooth s (v z) (diff f h))) ≤ δ + ε * L := by
  obtain ⟨u,hu,hw⟩ := hv.character C
  rw [C.mean_power]
  apply spectral_sum _ _ _ hu hw hε hv.positive hδ
  · exact fun _ => avg.nonneg fun _ _ => sq_nonneg _
  · rw [C.mass]
    exact pow_le_one₀ (avg.nonneg fun _ _ => sq_nonneg _) hp
  exact fun ξ => (C.derivative hf ξ).trans (mul_le_of_le_one_right (sq_nonneg _) hp)

end Pairing
end DG
end FourTerm
