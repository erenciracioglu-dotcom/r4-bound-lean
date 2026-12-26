module

public import FourTermBound.DVDRDraw
public import FourTermBound.DVDRView

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Local MeasureTheory Filter CX
namespace DR
variable {a m : ℕ} {i : Fin a} {x y r d L : ℝ}

open DT

variable {l : ℕ} {κ : ℝ} {V : Vec m → View a m}

lemma retained (v : Fin m ↪ Slots m a) (h : 2*a < m) :
    ∃ i j, v i = Sum.inl j := by
  by_contra! he
  have ht (i : Fin m) : ∃ j : Fin a ⊕ Fin a, v i = Sum.inr j := by
    cases hj : v i with
    | inl j => exact (he i j hj).elim
    | inr j => exact ⟨j,rfl⟩
  choose k hk using ht
  have hi : Function.Injective k := by
    intro i j hij
    apply v.injective
    rw [hk,hk,hij]
  have hc := Fintype.card_le_of_injective k hi
  simp only [Fintype.card_fin,Fintype.card_sum] at hc
  omega

/-- Negative control for the rejected first draft of stage 32. Requiring
a literal replacement on all of real space contradicts boundedness of
the view. Only equality for an outer label in the cube is appropriate. -/
theorem off_cube_conflict (h : 2*a < m) (V : Vec m → View a m)
    (v : Vec m → (Fin m ↪ Slots m a)) :
    ¬ ∀ x s t, (V x).join s t = draw (v x) (x,t,s) := by
  intro he
  let x : Vec m := fun _ => 2
  have hb : UnitBox (0 : Vec a) := fun _ => ⟨le_rfl,zero_le_one⟩
  obtain ⟨i,j,hj⟩ := retained (v x) h
  have hi := ((V x).inside 0 0 hb hb i).2
  rw [he,draw,hj] at hi
  norm_num [x] at hi

end DR
end FourTerm
