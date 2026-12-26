module

public import FourTermBound.DVDGFullSlope
public import FourTermBound.DVDGMeanCube
public import FourTermBound.DVDGCubePrice
public import FourTermBound.DVDGReturn

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DI.Sample
namespace DG
variable {n m p d N D k u l : ℕ} {I J : Box} {b R : ℝ}


variable {z w y : Pair} {s : Finset Pair}

variable {U : Fin I.n → ℕ} {i : Fin I.n} {x x' : Pt I.n}



namespace Axes
variable (A B C : Axes J.n) {F : Padded I → ℂ}
attribute [local irreducible] npowRec

lemma average_fee (hr : Ranges I J N U b)
    (hab : A.Separate B) (hac : A.Separate C) (hbc : B.Separate C)
    (hf : ∀ x, ‖F x‖ ≤ 1) (h₀ : (pairing I).cube F ≤ exp (-(b^40))) :
    (rule I J.n U).apply (fun P =>
      fee (exp (-(b^21))) (exp (b^24)) (exp (-(b^25))) (A.loss B C (DH.whole J) I F P))
        ≤ (exp (-(b^19)))^2 := by
  rw [path_avg]
  simp only [fee_avg I.present,fee_avg (show (choices J.n U).Nonempty from ⟨_,stopped _ _⟩)]
  apply Cubes.price hr.large
  rw [← path_avg]
  exact (A.estimate3 B C _ hab hac hbc
    (A.spread3 hr (by decide : 1 ≤ 35) (by decide))
    (B.spread3 hr (by decide : 1 ≤ 31) (by decide))
    (C.spread3 hr (by decide : 1 ≤ 28) (by decide))
    (exp_pos _) (exp_pos _).le (exp_pos _).le (exp_pos _).le (Cubes.scale_one hr.large) hf).trans
    (Cubes.scale_three hr.large hr.dim_bound (Cubes.scale_two hr.large h₀))

theorem sampled_cube (hr : Ranges I J N U b)
    (hf : ∀ x, ‖F x‖ ≤ 1) (h₀ : (pairing I).cube F ≤ exp (-(b^40))) :
    ∃ e : DI.Sample.Path I.n J.n → ℝ, (rule I J.n U).apply e ≤ exp (-(b^19)) ∧
      ∀ P, 0 ≤ e P ∧ ∀ a, simple a (exp (b^24)) (exp (-(b^21))) →
        ‖cavg J.sites (fun y => F (pad I (site P y)) * a y)‖ ≤ e P := by
  obtain ⟨A,B,C,hab,hac,hbc⟩ := six hr.dim
  let E := fun P => fee (exp (-(b^21))) (exp (b^24)) (exp (-(b^25)))
    (A.loss B C (DH.whole J) I F P)
  have he (P) : 0 ≤ E P := by
    have ht := A.loss_nn B C (DH.whole J) I F P
    unfold E fee
    positivity
  refine ⟨fun P => √(E P),root_mean I J.n U _ he
    (A.average_fee B C hr hab hac hbc hf h₀),fun P => ⟨sqrt_nonneg _,?_⟩⟩
  intro a ha
  rw [← DH.whole_support J]
  exact Real.le_sqrt_of_sq_le (A.test3 B C _ hab hac hbc P ha (exp_pos _) hf)

end Axes

end DG
end FourTerm
