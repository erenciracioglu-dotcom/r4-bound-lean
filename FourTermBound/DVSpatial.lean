module

public import FourTermBound.DVChart
public import FourTermBound.DVLocalScales

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace Local
variable {n d k : ℕ} {x v g : ℝ} {J : Box} {f : Pt J.n → ℝ}
    {A : Fin d → Quad J.n} {Z : Fin k → Quad J.n} {m : ℕ} {t : Pt d}

structure Spatial (n d k : ℕ) where
  W : Vec n → Vec d → ℝ
  ψ : Vec k → ℝ
  D : Fin k → Vec d

def Spatial.atY (U : Spatial n d k) (y : Vec n) : Window d k :=
  ⟨U.W y,U.ψ,U.D⟩

structure SpatialRegular (U : Spatial n d k) (L : ℝ) : Prop where
  regular : ∀ y, Regular (U.atY y) L
  lip : ∀ b, Lip (fun y => U.W y b) L

def SpatialScore (J : Box) (f : Pt J.n → ℝ) (g : ℝ) (A : Fin d → Quad J.n)
    (Z : Fin k → Quad J.n) (U : Spatial n d k) (Y : Pt J.n → Vec n)
    (m : ℕ) (t : Pt d) (v μ : ℝ) : Prop :=
  0 < ∑ q ∈ J.sites, if sheet (value A q) v m t then
    (f q-g) * liftedWeight (U.atY (Y q)) v (value A q) (value Z q) - μ else 0

variable {U : Spatial n d k} {Y : Pt J.n → Vec n}

lemma SpatialScore.below {μ : ℝ} (h : SpatialScore J f g A Z U Y m t v μ)
    (hu : SpatialRegular U (localLip x)) (hf : ∀ q ∈ J.sites, f q ≤ 1) (hμ : 0 ≤ μ) :
    g < 1 := by
  by_contra! hg
  apply not_le_of_gt h
  apply sum_nonpos
  intro q hq
  split
  · have h₀ := hu.regular (Y q)
    have hn := mul_nonneg (h₀.cap (arg (value A q) v)).1
      (h₀.test (lifted (U.atY (Y q)) (value A q) (value Z q))).1
    exact sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ((hf q hq).trans hg)) hn).trans hμ)
  · exact le_rfl

lemma vary {y y₀ : Vec n} (hx : 100 ≤ x) (hu : SpatialRegular U (localLip x))
    (hy : ∀ i, |y i - y₀ i| ≤ localRadius x) (b : Vec d) (z : Vec k) (v : ℝ) :
    |liftedWeight (U.atY y) v b z - liftedWeight (U.atY y₀) v b z| ≤ localMargin x := by
  have h := hu.lip (arg b v) y y₀ (localRadius x) (exp_pos _).le hy
  have ht := (hu.regular y).test (lifted (U.atY y) b z)
  unfold liftedWeight
  change |U.W y (arg b v) * _ - U.W y₀ (arg b v) * (U.atY y).ψ (lifted (U.atY y) b z)| ≤ _
  rw [← sub_mul,abs_mul,abs_of_nonneg ht.1]
  apply ((mul_le_of_le_one_right (abs_nonneg _) ht.2).trans h).trans
  have h₁ := local_error hx (d:=0) (by norm_num;linarith)
  have h₂ : 0 ≤ localLip x * localRadius x := mul_nonneg (exp_pos _).le (exp_pos _).le
  rw [Nat.cast_zero] at h₁
  linarith only [h₁,h₂]

theorem SpatialScore.freeze (h : SpatialScore J f g A Z U Y m t v (2*localMargin x))
    (hu : SpatialRegular U (localLip x)) (hx : 100 ≤ x)
    (hf : ∀ q ∈ J.sites, 0 ≤ f q ∧ f q ≤ 1) (hg : 0 ≤ g)
    (y₀ : Vec n) (hy : ∀ q ∈ J.sites, ∀ i, |Y q i - y₀ i| ≤ localRadius x) :
    ChartScore J f g A Z (U.atY y₀) m t v (localMargin x) := by
  have hg' := h.below hu (fun q hq => (hf q hq).2) (by unfold localMargin; positivity)
  apply lt_of_lt_of_le h
  apply sum_le_sum
  intro q hq
  split
  next =>
    have h₀ := vary hx hu (hy q hq) (value A q) (value Z q) v
    have ha : |f q - g| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith only [(hf q hq).1,(hf q hq).2,hg,hg']
    have he := mul_le_of_le_one_left (abs_nonneg _) ha |>.trans h₀
    rw [← abs_mul] at he
    linarith only [(abs_le.mp he).2]
  next => exact le_rfl

end Local
end FourTerm
