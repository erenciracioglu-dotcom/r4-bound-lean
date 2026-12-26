module

public import FourTermBound.DVDMFold
public import FourTermBound.DVReindex

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DE
variable {I : Box} {m n d k q D Q t : ℕ} {a b c u v r R L : ℝ}
  {V W : Progressions I.n} {x y : Vec I.n}

namespace Torus
variable {α : Type} {s : Finset α} {X : α → Vec m} {f : α → ℝ} {z w : Vec m}

def dist (z w : Vec m) : ℝ := ∑ i, |residual (z i-w i)|

lemma dist_nonneg (z w : Vec m) : 0 ≤ dist z w := sum_nonneg fun _ _ => abs_nonneg _

lemma dist_coord (z w : Vec m) (i : Fin m) : |residual (z i-w i)| ≤ dist z w :=
  single_le_sum (f:=fun j => |residual (z j-w j)|) (fun _ _ => abs_nonneg _) (mem_univ i)

lemma dist_self (z : Vec m) : dist z z = 0 := by
  have hz := Pack.residual_le 0 0
  simp only [Int.cast_zero,sub_zero,abs_zero] at hz
  simp only [dist,sub_self,le_antisymm hz (abs_nonneg _),sum_const_zero]

lemma dist_period (z w : Vec m) (p : Pt m) : dist (z+asReal p) w = dist z w := by
  apply sum_congr rfl
  intro i _
  have he := DM.folded_period (x:=z+asReal p-w) (y:=z-w) (fun j => ⟨p j, by
    simp only [Pi.sub_apply,Pi.add_apply,asReal]; ring⟩)
  have hi := congrFun he i
  simp only [DM.folded,Pi.sub_apply] at hi
  exact mul_left_cancel₀ (by norm_num : (4:ℝ) ≠ 0) hi

lemma dist_near (h : Bounded (z-w) r) (u : Vec m) :
    dist z u - dist w u ≤ m*r := by
  rw [dist,dist,← sum_sub_distrib]
  have he (i : Fin m) :
      |residual (z i-u i)| - |residual (w i-u i)| ≤ r := by
    apply (DM.fold_side _ _).trans
    rw [sub_sub_sub_cancel_right]
    exact h i
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_sum (s:=univ) fun i _ => he i

def envelope (hs : s.Nonempty) (X : α → Vec m) (f : α → ℝ) (L : ℝ) (z : Vec m) :=
  min 1 (s.inf' hs (fun x => f x+exp L*dist z (X x)))

variable (hs : s.Nonempty)

lemma envelope_bounds (hf : ∀ x ∈ s, 0 ≤ f x) (X : α → Vec m) (L : ℝ) (z : Vec m) :
    0 ≤ envelope hs X f L z ∧ envelope hs X f L z ≤ 1 := by
  refine ⟨le_min zero_le_one ?_,min_le_left _ _⟩
  apply Finset.le_inf'
  exact fun x hx => add_nonneg (hf x hx) (mul_nonneg (exp_pos _).le (dist_nonneg _ _))

lemma envelope_period (X : α → Vec m) (f : α → ℝ) (L : ℝ) (z : Vec m) (p : Pt m) :
    envelope hs X f L (z+asReal p) = envelope hs X f L z := by
  simp only [envelope,dist_period]

lemma envelope_upper (X : α → Vec m) (f : α → ℝ) (L : ℝ) (z : Vec m) {i : α} (hi : i ∈ s) :
    envelope hs X f L z ≤ f i + exp L * dist z (X i) :=
  (min_le_right _ _).trans (inf'_le _ hi)

lemma envelope_near (h : Bounded (z-w) r) (hr : 0 ≤ r)
    (X : α → Vec m) (f : α → ℝ) (L : ℝ) :
    envelope hs X f L z - envelope hs X f L w ≤ exp L * (m*r) := by
  rw [sub_le_comm]
  refine le_min ?_ ?_
  · exact (sub_le_self _ (by positivity)).trans (min_le_left _ _)
  apply Finset.le_inf'
  intro i hi
  have he := mul_le_mul_of_nonneg_left (dist_near h (X i)) (exp_pos L).le
  linarith only [he,envelope_upper hs X f L z hi]

end Torus

end DE
end FourTerm
