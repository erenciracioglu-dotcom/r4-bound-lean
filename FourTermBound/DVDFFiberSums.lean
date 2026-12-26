module

public import FourTermBound.DVDFInterPeriod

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

omit [Fintype β] in
lemma power_unique {k : Finset β → ℝ}
    (he : ∀ t : Finset β, ∑ u ∈ t.powerset, g u = ∑ u ∈ t.powerset, k u) (t : Finset β) :
    g t = k t := by
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    have hp : t ∈ t.powerset := mem_powerset.mpr (Subset.refl t)
    have hh := he t
    rw [← add_sum_erase _ g hp,← add_sum_erase _ k hp] at hh
    have hk : ∑ u ∈ t.powerset.erase t, g u = ∑ u ∈ t.powerset.erase t, k u := by
      apply sum_congr rfl
      intro u hu
      obtain ⟨hne,hm⟩ := mem_erase.mp hu
      exact ih u (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hm,hne⟩)
    rw [hk] at hh
    exact add_right_cancel hh

def component (L : β → ℕ) (f : (Pt n → ℂ) → ℝ) (t : Finset β) :=
  ∑ Z ∈ spectrum n (period L univ) with labelsOf L Z = t, f Z

lemma components (L : β → ℕ) (f : (Pt n → ℂ) → ℝ) (A : Finset (Finset β)) :
    ∑ t ∈ A, component L f t =
      ∑ Z ∈ spectrum n (period L univ) with labelsOf L Z ∈ A, f Z := by
  have hh (Z) (hz : Z ∈ (spectrum n (period L univ)).filter
      (fun Z => labelsOf L Z ∈ A)) : labelsOf L Z ∈ A := (mem_filter.mp hz).2
  rw [← sum_fiberwise_of_maps_to hh f]
  apply sum_congr rfl
  intro t ht
  unfold component
  apply sum_congr _ (fun _ _ => rfl)
  ext Z
  rw [mem_filter,mem_filter,mem_filter]
  exact ⟨fun h => ⟨⟨h.1,h.2.symm ▸ ht⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩

lemma System.group (h : System L) (f : (Pt n → ℂ) → ℝ) (t : Finset β) :
    ∑ u ∈ t.powerset, component L f u = ∑ Z ∈ spectrum n (period L t), f Z := by
  rw [components]
  apply sum_congr _ (fun _ _ => rfl)
  ext Z
  rw [mem_filter,mem_powerset,h.spectral (t:=t)]

lemma System.resolve (h : System L)
    (he : ∀ t : Finset β, ∑ u ∈ t.powerset, g u = ∑ Z ∈ spectrum n (period L t), f Z)
    (A : Finset (Finset β)) :
    ∑ t ∈ A, g t =
      ∑ Z ∈ spectrum n (period L univ) with labelsOf L Z ∈ A, f Z := by
  rw [← components]
  exact sum_congr rfl fun t _ => power_unique (fun s => (he s).trans (h.group f s).symm) t

end DF.Residues
end FourTerm
