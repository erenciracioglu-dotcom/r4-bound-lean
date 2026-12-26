module

public import FourTermBound.DVPeriodBox
public import FourTermBound.DVChartCode
public import FourTermBound.DVFiberBoxes
public import FourTermBound.DVRows

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DL
open Matrix MeasureTheory FiberSum FiberSum.Cover
open scoped ENNReal

namespace Packing
variable {γ χ : Type} [Fintype γ] [DecidableEq γ] {M : Matrix γ γ ℝ} {R : ℝ}

open Grid Local Smoothing
variable {d : ℕ} {W : Kernel d} {S : RealAxes W γ} {v : ℝ}
  (K : Code S M χ) {σ : χ → ℝ}

structure Bounds (K : Code S M χ) (σ : χ → ℝ) (v R : ℝ) : Prop where
  pos : 0 < v
  large : 1 ≤ R
  scales : ∀ i, 1 ≤ σ i
  along : ∀ z, (∀ k, |z k| ≤ 2*v) → ∀ i, |S.coords z i| ≤ R
  normal : ∀ i z, W.mem z → rowValue (K.sheet i) z = 0
  sizes : ∀ i, (∑ k, |(K.sheet i k:ℝ)|)*v ≤ R*σ i

variable {K} (h : Bounds K σ v R)

omit [DecidableEq γ] in
lemma digit_estimate (h : Bounds K σ v R) {x : Vec d} (hx : W.mem x)
    {z : Pt d} (hs : ∀ k, |(x-lift z) k| ≤ 2*v) (i : χ) :
    |(K.digit z i:ℝ)| ≤ 2*(R*σ i) := by
  have he : (K.digit z i:ℝ) = -rowValue (K.sheet i) (x-lift z) := by
    have hz := h.normal i x hx
    simp only [Code.digit,readRow,Int.cast_sum,Int.cast_mul,rowValue,Pi.sub_apply,
      mul_sub,sum_sub_distrib,lift]
    rw [show ∑ k, (K.sheet i k:ℝ)*x k = 0 from hz]
    ring
  rw [he,abs_neg]
  apply (abs_sum_le_sum_abs _ _).trans
  simp only [abs_mul]
  apply (sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hs k)
    (abs_nonneg (K.sheet i k:ℝ))).trans
  rw [← sum_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h.sizes i) (by norm_num)

variable [Fintype χ]

def casesOf (σ : χ → ℝ) (R : ℝ) := FiberSum.box (fun i => R*σ i) 5

def coverCost (K : Code S M χ) (σ : χ → ℝ) (R : ℝ) (x : Vec d) (u : γ → ℝ) :=
  ∑ z ∈ casesOf σ R, serial M R (S.coords x + K.drift (lift z)) u

omit [DecidableEq γ] in
lemma covers_one (h : Bounds K σ v R) {x : Vec d} (hx : W.mem x)
    (u : γ → ℝ) (z : Pt d)
    (hs : ∀ k, |(x + S.embed (M.mulVec u) - lift z) k| ≤ 2*v) :
    1 ≤ coverCost K σ R x u := by
  have ha : W.mem (x+S.embed (M.mulVec u)) := by
    intro i
    simp only [rowValue,Pi.add_apply,mul_add,sum_add_distrib]
    exact (congrArg₂ (· + ·) (hx i) (S.inside (M.mulVec u) i)).trans (zero_add _)
  have hd : K.digit z ∈ casesOf σ R := by
    apply box_mem.mpr
    intro i
    exact (digit_estimate h ha hs i).trans (mul_le_mul_of_nonneg_right (by norm_num)
      (mul_nonneg (zero_le_one.trans h.large) (zero_le_one.trans (h.scales i))))
  unfold coverCost
  apply le_trans _ (single_le_sum (fun _ _ => bot_le) hd)
  unfold serial
  apply le_trans _ (le_tsum (fun k : γ → ℤ => chunk R
    (M.mulVec (u+lift k) + (S.coords x + K.drift (lift (K.digit z))))) (K.label z))
  apply le_of_eq
  symm
  apply chunk_one
  rw [show M.mulVec (u+lift (K.label z)) + (S.coords x + K.drift (lift (K.digit z))) =
    K.base (x+S.embed (M.mulVec u)) (K.digit z) (K.label z) by
      rw [Code.base,mulVec_add,map_add,S.left]; abel,K.base_identity]
  exact h.along _ hs

end Packing
end DL
end FourTerm
