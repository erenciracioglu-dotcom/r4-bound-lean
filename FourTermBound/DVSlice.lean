module

public import FourTermBound.DVRefine
public import FourTermBound.DVClassMean

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


open Grid Smoothing

namespace DT
variable {n a l g : ℕ} {x t : ℝ} {R : Blocks n a l} {V : Progressions n} {N : Vec a}

/-- Before the arithmetic restrictions of DT the actual axes use the original slice. -/
structure Side (x : ℝ) (V : Progressions n) (j : Fin n) (U : ℝ) : Prop where
  support : ∀ u ∈ V.support, 0 ≤ u j ∧ (u j:ℝ) < ⌊exp (-x)*U⌋₊
  length : (⌊exp (-x)*U⌋₊:ℝ) * exp (-x) ≤ V.len j

structure Slice (x t : ℝ) (R : Blocks n a l) (V : Progressions n) (N : Vec a) : Prop where
  size : ∀ i, exp (5*x) ≤ N i
  limit : ∀ i, N i^2 ≤ t^1000
  origin : R.offset = 0
  step : (V.step:ℝ) ≤ exp x
  lin : ∀ i, Side x V (R.r i) (N i^2)
  paired : ∀ i j, Side x V (R.x i j) (N i) ∧ Side x V (R.y i j) (N i)

lemma Side.refine {j : Fin n} {U : ℝ} (h : Side x V j U)
    (hg : 0 < g) (hb : (↑(V.step*g):ℝ) ≤ exp (x^250))
    {z : Pt n} (hz : z ∈ V.box.sites) : Subaxis x (V.refineAt hg z) j U := by
  obtain ⟨hr,hs,ht⟩ := V.fit hg hz j
  have hh : (g:ℝ) ≤ exp (x^250) :=
    (Nat.cast_le.mpr (Nat.le_mul_of_pos_left g V.positive)).trans hb
  refine ⟨fun u hu => h.support u ?_,V.len j,g,rems g z j,h.length,hh,hr,hs,ht,rfl⟩
  rw [V.class_support hg hz] at hu
  exact (mem_filter.mp hu).1

lemma Slice.refine (h : Slice x t R V N)
    (hg : 0 < g) (hb : (↑(V.step*g):ℝ) ≤ exp (x^250))
    {z : Pt n} (hz : z ∈ V.box.sites) : Actual x t R (V.refineAt hg z) N :=
  ⟨h.size,h.limit,h.origin,hb,fun i => (h.lin i).refine hg hb hz,fun i j =>
    ⟨(h.paired i j).1.refine hg hb hz,(h.paired i j).2.refine hg hb hz⟩⟩

lemma choose_slice (h : Slice x t R V N)
    (hg : 0 < g) (hb : (↑(V.step*g):ℝ) ≤ exp (x^250))
    {b : ℝ} {f : Pt n → ℝ} (hf : b < avg V.support f) :
    ∃ (U : Progressions n) (u : Pt n), Actual x t R U N ∧
      (∀ z ∈ U.support, rems (V.step*g) z = u) ∧ b < avg U.support f := by
  obtain ⟨u,hu,hh⟩ := avg.class_select (rems (d:=n) (V.step*g)) V.present hf
  rw [← V.image_point] at hu
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
  refine ⟨V.refineAt hg z,rems (V.step*g) (V.point z),h.refine hg hb hz,?_⟩
  have he : (V.refineAt hg z).support = V.support.filter
      (fun y => rems (V.step*g) y = rems (V.step*g) (V.point z)) := by
    rw [V.class_support hg hz]
    ext y
    rw [mem_filter,mem_filter,matches_iff]
  rw [he]
  exact ⟨fun _ hy => (mem_filter.mp hy).2,hh⟩

end DT
end FourTerm
