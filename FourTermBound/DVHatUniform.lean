module

public import FourTermBound.DVHatCubes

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

omit [NeZero q] in
lemma code_at {ι β : Type} [Fintype ι] {s : Finset β} {f : ι → β}
    (h : f ∈ Hat.family ι s) (i : ι) : f i ∈ s := Fintype.mem_piFinset.mp h i

def interpolate (A : Chart p w U) (q : ℕ) [NeZero q] (b : ℝ) (W : Table I.n j → ℂ) (X : Table I.n j) :=
  ∑ v ∈ codes A j q b, coarse A b W v * (kernelAt A b X v:ℂ)

include call in
lemma kernel_here (hb : 100 ≤ b) (hv : v ∈ codes A j q b) (hx : kernelAt A b X v ≠ 0) :
    ∀ s, here A (site (I:=I) X s) := by
  intro s
  exact active_site call (resolution_low hb) (code_at hv s) (Hat.nonzero hx s)

include call in
lemma smooth_match (hb : 100 ≤ b) (hW : SmoothWeight A b q W) (hx : X ∈ siteCubes I j)
    (hy : Y ∈ siteCubes I j) (hv : v ∈ codes A j q b)
    (hx' : kernelAt A b X v ≠ 0) (hy' : kernelAt A b Y v ≠ 0) :
    ‖W X-W Y‖ ≤ exp (-(b^40)) := by
  have hM := resolution_low hb
  have hm (s : Face j) := shared_site (by omega : 0 < resolution b)
    (v:=v s) (x:=site (I:=I) X s) (y:=site (I:=I) Y s)
    (Hat.nonzero hx' s) (Hat.nonzero hy' s)
  apply le_trans _ (resolution_error hb)
  exact hW.lip _ hx _ hy (kernel_here call hb hv hx') (kernel_here call hb hv hy')
    (fun s => (hm s).1) _ (by positivity) (fun s => (hm s).2.1) (fun s => (hm s).2.2)

include call in
theorem interpolation (hb : 100 ≤ b) (hW : SmoothWeight A b q W) (hx : X ∈ siteCubes I j) :
    ‖W X-interpolate A q b W X‖ ≤ exp (-(b^40)) := by
  exact Hat.interpolate (f:=kernelAt (q:=q) A b) (u:=codes A j q b) (exp_pos _).le
    (fun _ _ _ _ => kernel_nn A _) (fun _ _ => kernel_cap A q)
    (fun _ hx hn => kernel_full call hW hx hn)
    (fun _ hx _ hy _ hv => smooth_match call hb hW hx hy hv) _ hx

end LiftLaw
end DN
end FourTerm
