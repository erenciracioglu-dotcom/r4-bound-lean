module

public import FourTermBound.DVSampleContact

@[expose] public section

/-!
# A contact depends on the function only through its values on the block

Written by Claude (step C7 for `SampleContacts`, for the assembly). The
statement `contacts` bounds the function `a` by one on the sites of the box
only, while several of Astra's lemmas used in step C6 ask for a bound at
every point. The function is therefore cut off at absolute value one
(`clampOne`): on the sites nothing changes. Along a sample the two functions
agree at every point of the block of a window (`clamp_site`), and Astra's
`Contact`, the score, `winning` and `represented` depend on the function
only through its values on the block (`Contact.congr`, `winning_clamp`,
`represented_unclamp`).
-/

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DX
open DN DN.Segment

section congr
variable {β : Type} {d k : ℕ} {F : Test d k} {s : Finset β} {a a' : β → ℝ}

theorem visible_congr {ι : Type} (u : Finset ι) {T₁ T₂ : ι → β → ℂ} (δ : ℝ)
    (h : ∀ j ∈ u, ∀ i ∈ s, T₁ j i = T₂ j i) :
    Signal.visible s u T₁ δ = Signal.visible s u T₂ δ := by
  unfold Signal.visible
  refine Finset.filter_congr fun j hj => ?_
  rw [cavg.congr (h j hj)]

theorem active_congr {b : ℝ} (D : DJ.Expansion F b) (h : ∀ i ∈ s, a i = a' i)
    (X : β → Vec d) (Z : β → Vec k) (δ : ℝ) :
    Signal.active D s a X Z δ = Signal.active D s a' X Z δ := by
  unfold Signal.active
  exact visible_congr _ δ fun j _ i hi => by
    unfold Signal.amplitude
    rw [h i hi]

theorem hidden_congr {b : ℝ} (D : DJ.Expansion F (b^2)) (h : ∀ i ∈ s, a i = a' i)
    (X : β → Vec d) (Z : β → Vec k) :
    Signal.hidden D s a X Z = Signal.hidden D s a' X Z := by
  unfold Signal.hidden
  rw [active_congr D h]

theorem important_congr (b : ℝ) (h : ∀ i ∈ s, a i = a' i) (W : β → Test 0 k)
    (θ : β → Vec k) : Signal.important b s a W θ = Signal.important b s a' W θ := by
  unfold Signal.important
  exact visible_congr _ _ fun j _ i hi => by
    unfold Signal.spectrum
    rw [h i hi]

/-- A contact for a function is a contact for any function with the same
values on the set. -/
theorem Contact.congr {b r : ℝ} {X : β → Vec d} {Z : β → Vec k}
    {ok : (β → Signal.Pair d k) → Prop} (h : ∀ i ∈ s, a i = a' i)
    (hc : Signal.Contact b r F s a X Z ok) : Signal.Contact b r F s a' X Z ok := by
  obtain ⟨D,m,T₀,θ,φ,hT,hm,ho⟩ := hc
  unfold Signal.Contact
  refine ⟨D,m,?_⟩
  rw [← hidden_congr D h X Z]
  refine ⟨T₀,θ,φ,hT,?_,?_⟩
  · intro i hi u hu
    exact hm i hi u (by
      rw [important_congr T₀.cost h]
      exact hu)
  · intro x hx
    exact ho x (by
      unfold Signal.Inserted.core Signal.residualSpace at hx ⊢
      rw [important_congr T₀.cost h]
      exact hx)

end congr

/-- A function cut off at absolute value one. -/
def clampOne {n : ℕ} (a : Pt n → ℝ) : Pt n → ℝ := fun x => max (-1) (min 1 (a x))

theorem clampOne_abs {n : ℕ} (a : Pt n → ℝ) (x : Pt n) : |clampOne a x| ≤ 1 := by
  unfold clampOne
  rw [abs_le]
  exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem clampOne_eq {n : ℕ} {a : Pt n → ℝ} {x : Pt n} (h : |a x| ≤ 1) :
    clampOne a x = a x := by
  unfold clampOne
  obtain ⟨h1,h2⟩ := abs_le.mp h
  rw [min_eq_right h2,max_eq_right h1]

variable {p d : ℕ} {w : ℝ} {I : Box} {U : Fiber I d} {A : Chart p w U}

/-- Along a sample the cut-off function agrees with the function at every
point of the block of a window. -/
theorem clamp_site {a : Pt I.n → ℝ} (ha : ∀ i ∈ I.sites, |a i| ≤ 1) (Z : Window A)
    (R : Drawn A) :
    ∀ y ∈ Z.V.support, (clampOne a ∘ R.R.site) y = (a ∘ R.R.site) y :=
  fun _ hy => clampOne_eq (ha _ (R.R.into (Z.fits.subset hy)))

theorem winning_clamp {a : Pt I.n → ℝ} (ha : ∀ i ∈ I.sites, |a i| ≤ 1) {Z : Window A}
    {R : Drawn A} (h : winning Z a R) : winning Z (clampOne a) R := by
  obtain ⟨hg,g,hs⟩ := h
  refine ⟨hg,g,hs.trans_eq ?_⟩
  unfold DI.Item.score
  refine avg.congr fun y hy => ?_
  show (a ∘ R.R.site) y * _ = (clampOne a ∘ R.R.site) y * _
  rw [clamp_site ha Z R y hy]

theorem represented_unclamp {a : Pt I.n → ℝ} (ha : ∀ i ∈ I.sites, |a i| ≤ 1)
    {Z : Window A} {Y : Finset (SiteMaps Z)} {R : Drawn A}
    (h : represented Y (clampOne a) R) : represented Y a R := by
  obtain ⟨hg,g,hs,hc⟩ := h
  refine ⟨hg,g,hs.trans_eq ?_,Contact.congr (clamp_site ha Z R) hc⟩
  unfold DI.Item.score
  refine avg.congr fun y hy => ?_
  show (clampOne a ∘ R.R.site) y * _ = (a ∘ R.R.site) y * _
  rw [clamp_site ha Z R y hy]

end DX
end FourTerm
