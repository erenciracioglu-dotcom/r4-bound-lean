module

public import FourTermBound.DVRichDraws
public import FourTermBound.DVAllTests

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DI.Sample
variable {I J : Box} {n m N : ℕ} {f : Pt I.n → ℝ} {a c b t : ℝ}

variable {ε : ℝ} {U : Fin I.n → ℕ} {V : Slopes I.n J.n} {P : Path I.n J.n}

variable {C D : ℕ} {z α β : ℝ} {A : Item}
open Cover


/-- Cost of one fixed-dimensional score test, independent of ambient dimension. -/
def localCost (D : ℕ) (t : ℝ) := ((D:ℝ)*(2+complexity t))^225

/-- The DC (7) and DGtests §3 input at dimension 32 only.
No common test and no claims about random paths enter this statement. -/
def Absolute (D : ℕ) (c : ℝ) : Prop :=
  ∀ (J : Box) (N : ℕ), Sides J N → (∀ j, D ≤ J.H j) →
    ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∀ f : Pt J.n → ℝ, Sparse J f → t/4 ≤ avg J.sites f →
        ∃ A : Item, A.allowed D (localCost D t) t ∧
          scored A J.sites (fun y => f y-(1+8*c)*avg J.sites f)
            (exp (-(localCost D t/2)))

def baseline (c α : ℝ) := (1+2*c)*α

def onBox (I : Box) (g : Pt I.n → ℝ) (x : Pt I.n) :=
  if x ∈ I.sites then g x else 0

def weight (I : Box) (f : Pt I.n → ℝ) (c : ℝ) :=
  onBox I (fun x => (f x-(1+c)*baseline c (avg I.sites f))/2)

lemma comparison (hc : 0 < c) (hc' : c ≤ 1/16) (ha : 0 ≤ α)
    (hv : (1-c)*α ≤ β) : (1+c)*baseline c α ≤ (1+8*c)*β := by
  have h : (1+c)*(1+2*c) ≤ (1+8*c)*(1-c) := by
    nlinarith only [hc,mul_le_mul_of_nonneg_left hc' hc.le]
  rw [baseline,← mul_assoc]
  apply (mul_le_mul_of_nonneg_right h ha).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hv (by positivity)

lemma sample_density (hc' : c ≤ 1/16) (ht : 0 < t) (ha : t/2 ≤ α)
    (hv : (1-c)*α ≤ β) : t/4 ≤ β := by
  apply le_trans _ hv
  have hp : 0 ≤ α := by linarith only [ha,ht]
  linarith only [ha,ht,mul_le_mul_of_nonneg_right hc' hp]

lemma weight_cap (hc : 0 < c) (hc' : c ≤ 1/16) (hf : Sparse I f) (x : Pt I.n) :
    |weight I f c x| ≤ 1 := by
  unfold weight onBox
  split
  · rename_i hx
    have hp := avg.nonneg (f:=f) (s:=I.sites) fun x h => (hf.bounds x h).1
    have hq := avg.bound (f:=f) (s:=I.sites) ⟨_,I.origin⟩ fun x h => (hf.bounds x h).2
    have he : (1+c)*baseline c (avg I.sites f) ≤ 2 := by
      rw [baseline,← mul_assoc]
      apply (mul_le_of_le_one_right (by positivity) hq).trans
      nlinarith only [hc,hc',mul_le_mul_of_nonneg_left hc' hc.le]
    have hu : 0 ≤ (1+c)*baseline c (avg I.sites f) := by unfold baseline; positivity
    rw [abs_le]
    constructor <;> linarith only [hu,he,(hf.bounds x hx).1,(hf.bounds x hx).2]
  norm_num

end DI.Sample
end FourTerm
