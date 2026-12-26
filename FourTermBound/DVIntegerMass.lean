module

public import FourTermBound.DVChannelReal

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace FiberSum.Split
open Matrix MeasureTheory
variable {α ι : Type} [Fintype α] [Fintype ι]
  {a : ℝ} {w : ι → ℤ → ℝ} {d : ι → ℝ} (R : Matrix α ι ℤ)
open LinearMesh

def support (d : ι → ℝ) := (box d 3).image R.mulVec

lemma test_event (d : ι → ℝ) (w : ι → ℤ → ℝ) (H : (α → ℤ) → ℝ) :
    ∑ z ∈ support R d, event R d w z * H z =
      ∑ u ∈ box d 3, (∏ k, w k (u k))*H (R.mulVec u) := by
  simp only [event,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro u hu
  have hm : R.mulVec u ∈ support R d := mem_image_of_mem _ hu
  simp [mul_ite,ite_mul,hm]

theorem conserved (hw : ∀ i, Sample (d i) a (w i)) :
    ∑ z ∈ support R d, event R d w z = 1 := by
  have h := test_event R d w (fun _ => 1)
  simp only [mul_one] at h
  have hh := prod_univ_sum (fun i => interval (3*d i)) (fun i n => w i n)
  simp only [(hw _).total,prod_const_one] at hh
  exact h.trans hh.symm

lemma event_nn (hw : ∀ i, Sample (d i) a (w i)) (z : α → ℤ) : 0 ≤ event R d w z := by
  apply sum_nonneg
  intro i _
  exact mul_nonneg (prod_nonneg fun k _ => (hw k).nn _) (by split <;> norm_num)

end FiberSum.Split



open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DN
variable {p d C : ℕ} {w t c δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

variable {n a l m : ℕ} {b : ℝ}

open Matrix Cubes Cubes.Count FiberSum FiberSum.Split FiberSum.LinearMesh DM
variable {j : ℕ} {Y : ℝ}

namespace CoeffRow
variable (R : CoeffRow p n) {X X' : Table n j} {e : Moving j × Bool → Fin n}

namespace Valid
variable {R} (h : R.Valid e X b)
include h

theorem sum_discrete (hw : R.Wide Y) :
    ∑ z ∈ Split.support (quadratics X) (R.unit Y), R.discrete Y X z =
      Y^Fintype.card (Pos j) := by
  unfold discrete
  rw [← Finset.mul_sum,Split.conserved _ (h.inputs hw),mul_one]

end Valid
end CoeffRow
end DN
end FourTerm
