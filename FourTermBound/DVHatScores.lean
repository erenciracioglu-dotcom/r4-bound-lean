module

public import FourTermBound.DVHatError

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

open Cubes Cubes.Count
variable {j q : ℕ} {V : Progressions A.total} {s : ℝ}

namespace LiftLaw
variable (call : Call p C δ w t I f U)

variable {Q : ℕ} {x y : Pt I.n} {h : ℝ} {e : Assign A j q}

variable {M : ℕ}
variable {X Y : Table I.n j} {W : Table I.n j → ℂ}

variable [NeZero q] {v : Code A j q}
variable {u : Vectors A j}

variable {g : Face j → Pt I.n → ℂ}

abbrev Node (A : Chart p w U) (j q : ℕ) := Code A j q × Vectors A j

def nodes (A : Chart p w U) (V : Progressions A.total) (e : Assign A j q) (b : ℝ) :=
  codes A j q b ×ˢ (factors A V e b).indices (b^30)

def weightAt (A : Chart p w U) (V : Progressions A.total)
    (e : Assign A j q) (b : ℝ) (W : Table I.n j → ℂ) (n : Node A j q) :=
  coarse A b W n.1 * (factors A V e b).weight n.2

def twistAt (A : Chart p w U) (V : Progressions A.total)
    (e : Assign A j q) (b : ℝ) (n : Node A j q) := twisted A V e b n.1 n.2

def insertion (g : Face j → Pt I.n → ℂ) (X : Table I.n j) :=
  ∏ s, g s (site (I:=I) X s)

def spatialModel (A : Chart p w U) (V : Progressions A.total) (e : Assign A j q)
    (W : Table I.n j → ℂ) (g : Face j → Pt I.n → ℂ) :=
  cavg (siteCubes I j) fun X => W X * outputAvg A V e (observed A X) * insertion (I:=I) g X

omit [NeZero q] in
lemma product_at (n : Node A j q) :
    (∏ s, g s (site (I:=I) X s)*twistAt A V e b n s (site (I:=I) X s)) =
      insertion (I:=I) g X * ((kernelAt A b X n.1:ℂ) *
        (factors A V e b).phaseAt n.2 (observed A X)) := by
  rw [prod_mul_distrib,at_observed]
  simp only [twistAt,twisted,prod_mul_distrib,insertion,kernelAt,Complex.ofReal_prod,site]

lemma node_value :
    (∑ n ∈ nodes A V e b, weightAt A V e b W n *
      (∏ s, g s (site (I:=I) X s)*twistAt A V e b n s (site (I:=I) X s))) =
      interpolate A q b W X * (factors A V e b).series (b^30) (observed A X) *
        insertion (I:=I) g X := by
  simp only [product_at,weightAt,nodes,sum_product,interpolate,Series.Bundle.series,
    sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma node_mean :
    (∑ n ∈ nodes A V e b, weightAt A V e b W n * spatialScore I g (twistAt A V e b n)) =
      cavg (siteCubes I j) (fun X =>
        interpolate A q b W X * (factors A V e b).series (b^30) (observed A X) *
          insertion (I:=I) g X) := by
  simp only [spatialScore,← cavg.mul]
  rw [DJ.sum_cavg]
  exact cavg.congr fun _ _ => node_value

include call in
theorem model_error (hb : B p ≤ b) (H : DualBounds A b) (hW : SmoothWeight A b q W)
    (hp : (factors A V e b).Priced b) (hg : ∀ s y, ‖g s y‖ ≤ 1) :
    ‖spatialModel A V e W g - ∑ n ∈ nodes A V e b, weightAt A V e b W n *
      spatialScore I g (twistAt A V e b n)‖ ≤ exp (-(b^13)) := by
  rw [node_mean,spatialModel]
  apply cavg.dist (Count.present _ _)
  intro X hx
  rw [← sub_mul,norm_mul]
  have hc : ‖insertion (I:=I) g X‖ ≤ 1 := by
    rw [insertion,norm_prod]
    exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => hg _ _)
  exact (mul_le_of_le_one_right (norm_nonneg _) hc).trans (point_error call hb H hW hp hx)

end LiftLaw
end DN
end FourTerm
