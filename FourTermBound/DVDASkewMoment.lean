module

public import FourTermBound.DVDASkewRow

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open scoped ComplexConjugate
namespace DG.Skew
variable {G : Type} [AddCommGroup G] {A B D : Finset G} {a b c : G → ℂ}
  {x y w z : G} {L t : ℝ}

variable (K : Form G)

lemma row_move (hd : Domain B D c) (hx : x ∈ B) {u : G} (_hu : u ∈ B) (a : G → ℂ) :
    ∑ y ∈ D, row K a c x u y = ∑ z ∈ D, row K a c x u (z-x-u) := by
  apply sum_bij_ne_zero (fun y _ _ => y+u+x)
  · intro y _ hy
    apply hd.add x hx
    rw [add_sub_cancel_right,add_comm]
    intro hh
    simp [row,hh] at hy
  · intro y _ _ z _ _ he
    exact add_right_cancel (add_right_cancel he)
  · intro z _ hz
    refine ⟨z-x-u,hd.shift x hx _ ?_,hz,?_⟩
    · intro hh
      simp [row,hh] at hz
    abel
  intro y _ _
  rw [add_sub_cancel_right,add_sub_cancel_right]

lemma full_square (B : Finset G) (a c : G → ℂ) (y : G) :
    (↑(‖projection K B a c y‖^2):ℂ) = ∑ x ∈ B, ∑ u ∈ B, row K a c x u y := by
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  simp only [projection,map_sum,sum_mul,mul_sum,row]
  rw [sum_comm]

lemma identity (hd : Domain B D c) (a : G → ℂ) :
    (↑(∑ y ∈ D, ‖projection K B a c y‖^2):ℂ) =
      ∑ z ∈ D, moment K B (dual K a c z) := by
  simp only [Complex.ofReal_sum,full_square,moment]
  rw [sum_comm,sum_comm (s:=D) (t:=B)]
  apply sum_congr rfl
  intro x hx
  rw [sum_comm,sum_comm (s:=D) (t:=B)]
  apply sum_congr rfl
  intro u hu
  rw [row_move K hd hx hu]
  exact sum_congr rfl fun _ _ => row_eq K _ _ _ _ _

end DG.Skew
end FourTerm
