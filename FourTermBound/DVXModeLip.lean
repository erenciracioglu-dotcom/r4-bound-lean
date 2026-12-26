module

public import FourTermBound.DVXModeShift

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DX
open Grid DJ
open scoped ComplexConjugate

variable {d k : ℕ} {F : Test d k} {b : ℝ} {u : Pt k} {T : Vec d → ℂ}

lemma wave_diff (a c : ℝ) : ‖wave a - wave c‖ ≤ 8 * |a - c| := by
  have h : wave a = wave c * wave (a - c) := by
    rw [← wave.add]
    congr 1
    ring
  have e : wave a - wave c = wave c * (wave (a - c) - 1) := by
    rw [h]
    ring
  rw [e,norm_mul,wave.norm,one_mul]
  exact wave.upper _

lemma row_abs (κ : Fin d → ℝ) (x y : Vec d) {r : ℝ} (hd : Bounded (x - y) r) :
    |(∑ l, κ l * x l) - ∑ l, κ l * y l| ≤ (∑ l, |κ l|) * r := by
  rw [← sum_sub_distrib,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => ?_)
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (hd l) (abs_nonneg _)

/-- The periodic pair function is Lipschitz near the unit cube. -/
lemma pairH_local (h : Mode F b u T) {v' x y : Vec d} {r : ℝ} (hr : 0 ≤ r)
    (hv : Bounded v' 1) (hx : Bounded x 2) (hy : Bounded y 2) (hd : Bounded (x - y) r) :
    ‖pairH F u T v' x - pairH F u T v' y‖ ≤
      (2 * exp b + 8 * ∑ l, |kappa F.G u v' l|) * r := by
  have hx3 : Bounded x 3 := fun i => (hx i).trans (by norm_num)
  have hy3 : Bounded y 3 := fun i => (hy i).trans (by norm_num)
  have hxv : Bounded (x + v') 3 := fun i => by
    show |x i + v' i| ≤ 3
    exact (abs_add_le _ _).trans (by linarith only [hx i,hv i])
  have hyv : Bounded (y + v') 3 := fun i => by
    show |y i + v' i| ≤ 3
    exact (abs_add_le _ _).trans (by linarith only [hy i,hv i])
  have hdv : Bounded ((x + v') - (y + v')) r := by
    have e : (x + v') - (y + v') = x - y := by abel
    rw [e]
    exact hd
  have h1 : ‖T x - T y‖ ≤ exp b * r := h.lip x y r hr hx3 hy3 hd
  have h2 : ‖T (x + v') - T (y + v')‖ ≤ exp b * r := h.lip _ _ r hr hxv hyv hdv
  have h3 : ‖wave (-∑ l, kappa F.G u v' l * x l) - wave (-∑ l, kappa F.G u v' l * y l)‖ ≤
      8 * ((∑ l, |kappa F.G u v' l|) * r) := by
    refine (wave_diff _ _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    have e : -(∑ l, kappa F.G u v' l * x l) - -(∑ l, kappa F.G u v' l * y l) =
        -((∑ l, kappa F.G u v' l * x l) - ∑ l, kappa F.G u v' l * y l) := by ring
    rw [e,abs_neg]
    exact row_abs _ x y hd
  have e : pairH F u T v' x - pairH F u T v' y =
      (T x - T y) * conj (T (x + v')) * wave (-∑ l, kappa F.G u v' l * x l) +
      T y * conj (T (x + v') - T (y + v')) * wave (-∑ l, kappa F.G u v' l * x l) +
      T y * conj (T (y + v')) *
        (wave (-∑ l, kappa F.G u v' l * x l) - wave (-∑ l, kappa F.G u v' l * y l)) := by
    unfold pairH
    rw [map_sub]
    ring
  have n1 : ‖(T x - T y) * conj (T (x + v')) *
      wave (-∑ l, kappa F.G u v' l * x l)‖ ≤ exp b * r := by
    rw [norm_mul,norm_mul,wave.norm,mul_one,RCLike.norm_conj]
    exact (mul_le_mul h1 (h.cap _) (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
  have n2 : ‖T y * conj (T (x + v') - T (y + v')) *
      wave (-∑ l, kappa F.G u v' l * x l)‖ ≤ exp b * r := by
    rw [norm_mul,norm_mul,wave.norm,mul_one,RCLike.norm_conj]
    exact (mul_le_mul (h.cap y) h2 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have n3 : ‖T y * conj (T (y + v')) *
      (wave (-∑ l, kappa F.G u v' l * x l) - wave (-∑ l, kappa F.G u v' l * y l))‖ ≤
      8 * ((∑ l, |kappa F.G u v' l|) * r) := by
    rw [norm_mul,norm_mul,RCLike.norm_conj]
    have hc : ‖T y‖ * ‖T (y + v')‖ ≤ 1 :=
      (mul_le_mul (h.cap y) (h.cap _) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
    exact (mul_le_mul hc h3 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  rw [e]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add ((norm_add_le _ _).trans (add_le_add n1 n2)) n3).trans_eq ?_
  ring

/-- The periodic pair function is Lipschitz, for all pairs of points. -/
lemma pairH_lip (h : Mode F b u T) {v' : Vec d} (hv : Bounded v' 1) (x y : Vec d)
    {r : ℝ} (hr : 0 ≤ r) (hd : Bounded (x - y) r) :
    ‖pairH F u T v' x - pairH F u T v' y‖ ≤
      (2 + 2 * exp b + 8 * ∑ l, |kappa F.G u v' l|) * r := by
  have hS : 0 ≤ ∑ l, |kappa F.G u v' l| := sum_nonneg fun l _ => abs_nonneg _
  by_cases h1 : 1 ≤ r
  · have h2 : ‖pairH F u T v' x - pairH F u T v' y‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by linarith only [pairH_cap h v' x,pairH_cap h v' y])
    have h3 : (2:ℝ) * 1 ≤ (2 + 2 * exp b + 8 * ∑ l, |kappa F.G u v' l|) * r :=
      mul_le_mul (by linarith only [exp_pos b,hS]) h1 zero_le_one
        (by linarith only [exp_pos b,hS])
    linarith only [h2,h3]
  · rw [not_le] at h1
    obtain ⟨p,hp⟩ := floor_reduce x
    have hx0 : Bounded (x + asReal p) 2 := fun i => (hp i).trans (by norm_num)
    have hy0 : Bounded (y + asReal p) 2 := fun i => by
      have e : (y + asReal p) i = (x + asReal p) i - (x - y) i := by
        simp only [Pi.add_apply,Pi.sub_apply]
        ring
      rw [e]
      exact (abs_sub _ _).trans (by linarith only [hp i,hd i,h1])
    have hd0 : Bounded ((x + asReal p) - (y + asReal p)) r := by
      have e : (x + asReal p) - (y + asReal p) = x - y := by abel
      rw [e]
      exact hd
    have hl := pairH_local h hr hv hx0 hy0 hd0
    rw [pairH_periodic h v' x p,pairH_periodic h v' y p] at hl
    refine hl.trans (mul_le_mul_of_nonneg_right ?_ hr)
    linarith only []

end DX
end FourTerm
