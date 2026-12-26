module

public import FourTermBound.DVForecastCount

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DN
variable {p d C : ℕ} {w t c δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

variable {n a l m : ℕ} {b : ℝ}

open DT

variable {A : Chart p w U}

open MeasureTheory CX
variable {q : ℕ}

open DS


open LiftLaw
namespace Segment
variable (J : Segment A b) (R : Drawn A) (h : RealSize p A.a)

variable (x : Pt I.n) (u : Pt A.small.n) (v : Pt A.large.n) (r : Pt A.longs)

open DQ
variable {G : Panel A} {b' : ℝ} {β : Type} (s : Finset β) (L : β → Segment A b')
    (c : β → ℝ)

def ones (A : Chart p w U) : Panel A := fun _ _ _ _ _ => 1

lemma ones_period : Periodic (ones A) := fun _ _ _ _ _ => rfl

lemma base_nn : 0 ≤ base A x := by
  unfold base
  split
  · exact mul_nonneg (factor_pos (fun i => (A.omitted i).1)).le (cutoff_cap _).1
  exact le_rfl

lemma scale_nn : 0 ≤ scaleAt R x u v r := by
  have hs : 0 ≤ massFactor (DJ.squares A.small.N) := prod_nonneg fun _ _ => sq_nonneg _
  have hl : 0 ≤ massFactor (DJ.squares A.large.N) := prod_nonneg fun _ _ => sq_nonneg _
  unfold scaleAt price
  split_ifs <;> positivity

lemma bill_compare (F : β → Entries A) (H : Entries A)
    (he : ∀ u v r, ∑ i ∈ s, c i * F i u v r ≤ H u v r) :
    ∑ i ∈ s, c i * J.bill R x (F i) ≤ J.bill R x H := by
  unfold bill
  simp_rw [mul_left_comm (c _) ((T p:ℝ)^A.longs * (cover p w:ℝ)^(I.n+A.a))]
  rw [← mul_sum]
  have move {α : Type} (a : ℝ) (S : Finset α) (f : α → ℝ) :
      a * ∑ j ∈ S, f j = ∑ j ∈ S, a * f j := by rw [mul_sum]
  simp_rw [move (c _)]
  rw [sum_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum
  intro u _
  rw [sum_comm]
  apply sum_le_sum
  intro v _
  simp_rw [← avg.mul]
  rw [avg.commute_sum]
  apply avg.mono
  intro r _
  simp_rw [mul_left_comm (c _) (scaleAt R x u v r),← mul_sum]
  exact mul_le_mul_of_nonneg_left (he u v r) (scale_nn R x u v r)

end Segment
end DN
end FourTerm
