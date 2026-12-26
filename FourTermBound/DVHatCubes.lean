module

public import FourTermBound.DVHatMesh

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

def siteCubes (I : Box) (j : ℕ) := cubes j (spatialBox I)
def site (X : Table I.n j) (s : Face j) := Cubes.point (rows X) s

lemma site_mem (hx : X ∈ siteCubes I j) (s : Face j) : site (I:=I) X s ∈ I.sites := by
  rw [← spatial_set]
  exact (mem_cubes.mp hx) s

/-- The joint weight left after taking out the actual-axis
probabilities, including the spatial normalization. Its regularity
is needed only on spatial cubes with the stated chart and residues. -/
structure SmoothWeight (A : Chart p w U) (b : ℝ) (q : ℕ) (W : Table I.n j → ℂ) : Prop where
  size : (q:ℝ) ≤ exp (b^6)
  cap : ∀ X ∈ siteCubes I j, ‖W X‖ ≤ exp (b^24)
  support : ∀ X ∈ siteCubes I j, W X ≠ 0 → ∀ s, innerSite A (site (I:=I) X s)
  lip : ∀ X ∈ siteCubes I j, ∀ Y ∈ siteCubes I j,
    (∀ s, here A (site (I:=I) X s)) → (∀ s, here A (site (I:=I) Y s)) →
    (∀ s, matchesAt A q (site (I:=I) X s) (site (I:=I) Y s)) →
    ∀ h, 0 ≤ h →
    (∀ s i, |normalized I (site (I:=I) X s) i-normalized I (site (I:=I) Y s) i| ≤ h) →
    (∀ s i, |normalizedError A (site (I:=I) X s) i-normalizedError A (site (I:=I) Y s) i| ≤ h) →
    ‖W X-W Y‖ ≤ exp (b^35)*h

abbrev Code (A : Chart p w U) (j q : ℕ) := Face j → Mark A q
def codes (A : Chart p w U) (j q : ℕ) [NeZero q] (b : ℝ) :=
  Hat.family (Face j) (Hat.family (Slots A) (Hat.labels (resolution b) q))
def kernelAt (A : Chart p w U) (b : ℝ) (X : Table I.n j) (v : Code A j q) :=
  ∏ s, anchor A (resolution b) (site (I:=I) X s) (v s)
def coarse (A : Chart p w U) (b : ℝ) (W : Table I.n j → ℂ) (v : Code A j q) :=
  Hat.sample (siteCubes I j) W (kernelAt (q:=q) A b) v

lemma kernel_nn (A : Chart p w U) (v : Code A j q) : 0 ≤ kernelAt A b X v :=
  prod_nonneg fun _ _ => (anchor_cap _ _ _).1

lemma kernel_cap (A : Chart p w U) (q : ℕ) [NeZero q] :
    ∑ v ∈ codes A j q b, kernelAt A b X v ≤ 1 :=
  Hat.capped (f:=fun s => anchor A (resolution b) (site (I:=I) X s))
    (fun _ _ => (anchor_cap _ _ _).1) (fun _ => Hat.total_tile _ _ _)

include call in
lemma kernel_full [NeZero q] (hW : SmoothWeight A b q W) (hx : X ∈ siteCubes I j)
    (hn : W X ≠ 0) : ∑ v ∈ codes A j q b, kernelAt A b X v = 1 :=
  Hat.partition (f:=fun s => anchor A (resolution b) (site (I:=I) X s))
    (fun s => Hat.partition_tile _ _ (small_position call (site_mem hx s) (hW.support X hx hn s)))

end LiftLaw
end DN
end FourTerm
