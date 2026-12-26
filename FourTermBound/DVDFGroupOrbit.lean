module

public import FourTermBound.DVDFTransitive
public import FourTermBound.DVDFUniformLaw

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing DQ
namespace DF.Residues
open Tensor
variable {β Ω : Type} [DecidableEq β] [AddCommGroup Ω]
  {X : Ω → β → Ω} {F : β → Finset Ω} {T : Finset Ω} {k : ℕ} {ε : ℝ}

omit [DecidableEq β] in
lemma orbit_uniform (hx : ∀ x y i, X (x+X y i) i = X (x+y) i)
    (hm : ∀ i x, X x i ∈ F i)
    (he : ∀ i, ∀ x ∈ F i, X x i = x)
    (x : Ω) (i : β) (f : Ω → ℝ) :
    Tensor.mass (uniform (F i)) (fun a => f (orbitMap X x i a)) =
      Tensor.mass (uniform (F i)) f := by
  have hi : Set.InjOn (orbitMap X x i) (F i) := by
    intro y hy z hz hh
    have h1 := congrArg (fun a => X (-x+a) i) hh
    simp only [orbitMap,hx,neg_add_cancel_left,he i y hy,he i z hz] at h1
    exact h1
  have hs : (F i).image (orbitMap X x i) = F i :=
    eq_of_subset_of_card_le (image_subset_iff.mpr (fun _ _ => hm i _))
      (card_image_of_injOn hi).ge
  rw [unif,unif,avg,avg,← sum_image hi,hs]

variable [Fintype β]

lemma close_uniform (ht : T.Nonempty)
    (hx : ∀ x y i, X (x+X y i) i = X (x+y) i)
    (hm : ∀ i x, X x i ∈ F i)
    (he : ∀ i, ∀ x ∈ F i, X x i = x)
    (hl : ∀ s : Finset β, s.card ≤ k → ∀ w : β → Ω, (∀ i ∈ s, w i ∈ F i) →
      ∃ y : Ω, Tensor.Near (uniform T) y ε ∧ ∀ i ∈ s, X y i = w i) :
    Close (fun i => uniform (F i)) (uniform T) X k ε :=
  orbit_close (fun i => (full ⟨_,hm i 0⟩).unit) (full ht) hx (orbit_uniform hx hm he) hl


end DF.Residues
end FourTerm
