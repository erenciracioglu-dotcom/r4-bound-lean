module

public import FourTermBound.DVIntegerPair
public import FourTermBound.DVSpectral

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DJ
open Grid Smoothing
variable {n a l d k C : ℕ} {b : ℝ} {R : Blocks n a l} {U : Progressions n}
  {F : Test d k} {g : Orbit n d k} {N : Vec a} {M : Fin a → ℕ}

lemma card_by_axes (S : Finset (Pt a)) {w : ℝ}
    (h : ∀ i, ((S.image (fun m => m i)).card:ℝ) ≤ exp w) :
    (S.card:ℝ) ≤ exp (a*w) := by
  let f (i : Fin a) := S.image (fun m => m i)
  have hs : S ⊆ Fintype.piFinset f := by
    intro m hm
    exact Fintype.mem_piFinset.mpr fun i => mem_image_of_mem _ hm
  apply le_trans (Nat.cast_le.mpr (card_le_card hs))
  rw [Fintype.card_piFinset,Nat.cast_prod,exp_nat_mul]
  simpa only [prod_const,card_univ,Fintype.card_fin] using!
    prod_mono univ (fun i => ((f i).card:ℝ)) (fun _ => exp w) (fun _ => Nat.cast_nonneg _) h

/-- The counting estimate needed for the tail in DJ. We only need
the range r ≥ b^10. There is no upper bound on r. -/
theorem counting (hc : 100000 ≤ C) : Counting C := by
  intro n a l d k b R U F g N M ha _hl h hm u T ht r hr
  let S := above (mesh M) (coeff R U g M u T) r
  change (S.card:ℝ) ≤ _
  rcases S.eq_empty_or_nonempty with hs | ⟨v,hv⟩
  · rw [hs,card_empty,Nat.cast_zero]
    exact (exp_pos _).le
  have hb := h.big hc
  have hw := h.band hb hr ha
  have hS (m : Pt a) (hm : m ∈ S) (i : Fin a) : m i ∈ rangeInt (M i) :=
    Fintype.mem_piFinset.mp (mem_filter.mp hm).1 i
  have he (m : Pt a) (hm : m ∈ S) : Observed R U F g b r u (freq M m) :=
    Observed.of_mem ht hm
  apply le_trans _ (exp_monotone (h.band_total hr ha))
  apply card_by_axes
  intro i
  refine axis_count (hb.trans hw) hw (h.mesh_pos hm i) (hm i).2 U.positive h.step
    (h.scale_pos i).le ?_ (hS v hv i) ?_
  · intro j hj
    obtain ⟨m,h₀,rfl⟩ := mem_image.mp hj
    exact hS m h₀ i
  · intro j hj hi
    obtain ⟨m,h₀,rfl⟩ := mem_image.mp hj
    exact pair_inverse h hr hc ha (he m h₀) (he v hv) i hi

end DJ

variable {C : ℕ} {c δ : ℝ}

theorem modulus_conditional (hC : 100000 ≤ C) (hc : 0 < c) (hc' : c ≤ 1/4)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (align : DJ.Modulus C) (forward : ToDT C c δ) : Claim :=
  spectral_conditional (by omega : 100 ≤ C) hc hc' hδ hδ' (DJ.counting hC) align forward

end FourTerm
