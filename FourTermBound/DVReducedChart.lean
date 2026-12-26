module

public import FourTermBound.DVChartMass
public import FourTermBound.DVAtlas

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DL
open Grid Smoothing Local FiberSum.Cover DN.LiftLaw
attribute [local irreducible] K E B P T rank
variable {χ : Type} {p C d r k o a l : ℕ} {w t δ : ℝ} {I : Box}
  {f : Pt I.n → ℝ} {U : Fiber I d} {W : Kernel d}


/-- Data from the projected lattice. The deck matrix is expressed in
the normalized real coordinates. Only active sheet directions need
a bound on the length of the corresponding column. -/
structure Reduced (p : ℕ) (w : ℝ) {d : ℕ} (W : Kernel d) (r : ℕ) (χ : Type) [Fintype χ] where
  axes : RealAxes W (Fin r)
  M : Matrix (Fin r) (Fin r) ℝ
  code : Code axes M χ
  σ : χ → ℝ
  dim : r + Fintype.card χ = d
  det : M.det ≠ 0
  bound : Packing.Bounds code σ (chartWidth (B p) w) (exp (B p^3))
  along : ∀ i j, |axes.embed (basisVector i) j| ≤ 2*chartWidth (B p) w
  across : ∀ i, exp (10*B p) ≤ σ i → ∀ j,
    σ i * |code.extra (basisVector i) j| ≤ 2*chartWidth (B p) w


variable [Fintype χ]
namespace Reduced
variable (R : Reduced p w W r χ)
local notation "v" => chartWidth (B p) w


include R in
lemma pos : 0 < v := R.bound.pos
lemma positive (i : χ) : 0 < R.σ i := zero_lt_one.trans_le (R.bound.scales i)

lemma lift_unit (i : χ) : ∃ h : Pt d,
    R.code.extra (basisVector i) = R.axes.embed (R.axes.coords (lift h)) - lift h ∧
    ∀ j, (R.code.digit h j:ℝ) = basisVector i j := by
  obtain ⟨h,hz,-⟩ := R.code.onto (fun j => if j=i then 1 else 0) 0
  have he : lift (R.code.digit h) = basisVector i := by
    funext j
    simp [lift,Code.digit,hz,basisVector,apply_ite]
  refine ⟨h,?_,congrFun he⟩
  rw [← he]
  exact (R.code.across h).symm

lemma horizontal (i : χ) : R.axes.coords (R.code.extra (basisVector i)) = 0 := by
  obtain ⟨h,he,-⟩ := R.lift_unit i
  rw [he,map_sub,R.axes.left,sub_self]

lemma vertical (i j : χ) :
    -rowValue (R.code.sheet j) (R.code.extra (basisVector i)) = basisVector i j := by
  obtain ⟨h,he,hz⟩ := R.lift_unit i
  rw [he,← hz j]
  have h0 := R.bound.normal j _ (R.axes.inside (R.axes.coords (lift h)))
  simp only [Code.digit,readRow,Int.cast_sum,Int.cast_mul,rowValue,Pi.sub_apply,
    mul_sub,sum_sub_distrib,lift] at h0 ⊢
  rw [h0,zero_sub,neg_neg]

end Reduced
end DL
end FourTerm
