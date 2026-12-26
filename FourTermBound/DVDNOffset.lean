module

public import FourTermBound.DVTilt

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

def interior (p : ℕ) (I : Box) (x : Pt I.n) :=
  ∀ i, 8*tau (B p) ≤ (x i:ℝ)/I.H i ∧ (x i:ℝ)/I.H i ≤ 1-8*tau (B p)

namespace Chart
variable (A : Chart p w U)

def tailSite (u : Inputs A) (z : Pt A.total) : Pt I.n :=
  fun i => A.place u z i - u.1 i none

lemma tailSite_small (R : Spatial A) {z : Pt A.total} (hz : z ∈ A.box.sites) (i : Fin I.n) :
    |(A.tailSite R.inputs z i:ℝ)/I.H i| ≤ 2*tau (B p) := by
  have ht : 0 < tau (B p) := exp_pos _
  have hr := (R.small hz i).trans (div_le_div_of_nonneg_right (sigma_tau A.big) (by norm_num))
  have he := R.frame.narrow.displacement ht i
    (s:=Spatial.label A z ∘ A.first) (θ:=Spatial.label A z ∘ A.extra) (R.frame.tail_le i)
    (fun j => Spatial.label_bound hz (A.first j))
    (fun j => Spatial.label_bound hz (A.extra j))
  have hy := R.frame.hz i
  rw [abs_le] at hr he hy ⊢
  rw [tailSite,Int.cast_sub,sub_div,R.original,R.split,Frame.atReal,Frame.root]
  change -_ ≤ (R.frame.x i:ℝ)/I.H i + _ + _ + _ - (R.frame.x i:ℝ)/I.H i ∧
    (R.frame.x i:ℝ)/I.H i + _ + _ + _ - (R.frame.x i:ℝ)/I.H i ≤ _
  constructor <;> linarith only [ht,hr.1,hr.2,he.1,he.2,hy.1,hy.2]

def resetRoot (u : Inputs A) (x : Pt I.n) : Inputs A :=
  (fun i => Function.update (u.1 i) none (x i),u.2)

lemma place_reset (u : Inputs A) (x : Pt I.n) (z : Pt A.total) :
    A.place (A.resetRoot u x) z = x + A.tailSite u z := by
  funext i
  simp [place,resetRoot,tailSite]
  ring

end Chart
end DN
end FourTerm
