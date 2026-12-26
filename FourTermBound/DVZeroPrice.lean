module

public import FourTermBound.DVLabelEvents
public import FourTermBound.DVHatExpansion
public import FourTermBound.DVPricedError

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

open Cubes Cubes.Count
variable (x : Pt I.n) (u : Pt A.small.n) (v : Pt A.large.n)

open LiftLaw.ScalarWeight
variable (call : Call p C δ w t I f U) {r : ℝ}
    {V : Progressions A.total} {W : Table I.n 0 → ℂ}

lemma expansion [NeZero q] (e : Assign A 0 q) :
    (∑ i ∈ nodes A V e r,
      weightAt A V e r W i * twistAt A V e r i ∅ x) =
    interpolate A q r W (dotTable x) * (factors A V e r).series (r^30) (reads A x) := by
  simpa only [insertion,prod_zero_face,site,dot_face,one_mul,mul_one,reads] using
    (node_value (g:=fun _ _ => 1) (A:=A) (V:=V) (e:=e) (b:=r) (X:=dotTable x) (W:=W))

include call in
theorem zero_price (e : Assign A 0 q) (hq : 0 < q) (hv : DI.Slice r A.box V)
    (hr : B p ≤ r) (hd : DualBounds A r) (hw : SmoothWeight A r q W) :
    Within A (r^60) (exp (r^58)) (exp (-(r^13))) (fun x =>
      W (dotTable x) * outputAvg A V e (reads A x)) := by
  let : NeZero q := ⟨hq.ne'⟩
  let v (i : Node A 0 q) (x : Pt I.n) :=
    weightAt A V e r W i * twistAt A V e r i ∅ x
  have hp := factor_price call (by decide) hv hr e
  refine ⟨fun x => ∑ i ∈ nodes A V e r, v i x,?_,?_⟩
  · apply Price.raise _ (node_mass call hr hw hp)
    refine price_sum (nodes A V e r) (v:=v) (z:=fun i => ‖weightAt A V e r W i‖) ?_
    intro i hi
    obtain ⟨h₁,h₂⟩ := mem_product.mp hi
    simpa only [v,twistAt,mul_one] using
      (price_of_test (twist_term call hr hd hw h₁ hp h₂ ∅)).scale (weightAt A V e r W i)
  intro x hx
  have he : dotTable x ∈ siteCubes I 0 := by
    rw [siteCubes,dot_image,spatial_set]
    exact mem_image_of_mem _ hx
  simp only [v,expansion x e (r:=r) (V:=V) (W:=W)]
  exact point_error call hr hd hw hp he

end Segment
end DN
end FourTerm
