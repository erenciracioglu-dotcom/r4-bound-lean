module

public import FourTermBound.DVDFSpectrum
public import FourTermBound.DVDFRepresent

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

lemma System.compatible (h : System L) (h0 : Matches (period L (t ∩ u)) x z) :
    ∃ p, Matches (period L t) p x ∧ Matches (period L u) p z := by
  have ht : Disjoint t (u \ t) :=
    disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 hi
  obtain ⟨p,hp,hz⟩ := paste (h.disjoint ht) x z
  refine ⟨p,hp,(h.recognize (w:=observation L z) (fun _ _ => rfl)).mp ?_⟩
  intro i hi
  apply (matches_iff _ _ _).mp
  by_cases he : i ∈ t
  · exact (hp.mod (dvd_prod_of_mem L he)).trans (h0.mod (dvd_prod_of_mem L
      (mem_inter.mpr ⟨he,hi⟩)))
  exact hz.mod (dvd_prod_of_mem L (mem_sdiff.mpr ⟨hi,he⟩))

lemma System.meet (h : System L) (ht : Harmonic (period L t) Z)
    (hu : Harmonic (period L u) Z) : Harmonic (period L (t ∩ u)) Z := by
  refine ⟨h.period_pos _,ht.unit,ht.add,?_⟩
  intro x z hx
  obtain ⟨p,hp,hz⟩ := h.compatible hx
  exact (ht.periodic _ _ hp).symm.trans (hu.periodic _ _ hz)

lemma System.enlarge (h : System L) (ht : Harmonic (period L t) Z) (he : t ⊆ u) :
    Harmonic (period L u) Z := ht.lift (h.period_pos _) (by
    unfold period
    rw [← prod_sdiff he]
    exact dvd_mul_left _ _)

variable [Fintype β]

def labelsOf (L : β → ℕ) (Z : Pt n → ℂ) :=
  univ.filter fun i => ¬ Harmonic (period L (univ.erase i)) Z

lemma System.supports (h : System L) (ht : Harmonic (period L t) Z) :
    labelsOf L Z ⊆ t := by
  intro i hi
  by_contra hn
  exact (mem_filter.mp hi).2 (h.enlarge ht (fun j hj =>
    mem_erase.mpr ⟨fun he => hn (he ▸ hj),mem_univ j⟩))

lemma System.minimal (h : System L) (hu : Harmonic (period L univ) Z)
    (hs : labelsOf L Z ⊆ t) : Harmonic (period L t) Z := by
  suffices H : ∀ s : Finset β, Disjoint s (labelsOf L Z) →
      Harmonic (period L (univ \ s)) Z by
    simpa using H (univ \ t) (disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hi).2 (hs hj))
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simpa only [sdiff_empty] using hu
  | @insert i s hi ih =>
    intro hd
    have hh : Harmonic (period L (univ.erase i)) Z := by
      by_contra hn
      exact disjoint_left.mp hd (mem_insert_self _ _) (mem_filter.mpr ⟨mem_univ _,hn⟩)
    have he : univ \ insert i s = univ.erase i ∩ (univ \ s) := by
      ext j
      simp [not_or]
    rw [he]
    exact h.meet hh (ih (Disjoint.mono_left (subset_insert _ _) hd))

lemma System.spectral (h : System L) :
    Z ∈ spectrum n (period L t) ↔
      Z ∈ spectrum n (period L univ) ∧ labelsOf L Z ⊆ t := by
  rw [mem_spectrum (h.period_pos _),mem_spectrum (h.period_pos _)]
  exact ⟨fun hz => ⟨h.enlarge hz (subset_univ _),h.supports hz⟩,
    fun hz => h.minimal hz.1 hz.2⟩

end DF.Residues
end FourTerm
