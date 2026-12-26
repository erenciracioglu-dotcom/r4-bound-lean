module

public import FourTermBound.DVAdjacentLifts

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing
namespace DD
variable {d k m n f q D N : ℕ} {b r L B : ℝ} {I J : Box} {u : Pt k}
  {x y : Vec d} {G : Law d 1} {T : Vec d → ℂ}

def cut (T : Vec d → ℂ) (x : Vec d) := (shape 1 x:ℂ)*T x

structure Amplitude (φ : Vec d → ℂ) (L : ℝ) : Prop where
  cap : ∀ x, ‖φ x‖ ≤ 1
  support : ∀ x, φ x ≠ 0 → ∀ i, |x i| < 1
  lip : ∀ x y r, 0 ≤ r → Bounded (x-y) r → ‖φ x-φ y‖ ≤ exp L*r

structure LocalBound (T : Vec d → ℂ) (K : ℝ) : Prop where
  nn : 0 ≤ K
  cap : ∀ x, ‖T x‖ ≤ 1
  lip : ∀ x y r, 0 ≤ r → Bounded x 3 → Bounded y 3 →
    Bounded (x-y) r → ‖T x-T y‖ ≤ K*r

variable {K : ℝ}

lemma cut_support (h : cut T x ≠ 0) : ∀ i, |x i| < 1 :=
  open_support (fun he => h (by rw [cut,he,Complex.ofReal_zero,zero_mul]))

lemma LocalBound.cut_cap (h : LocalBound T K) (x : Vec d) : ‖cut T x‖ ≤ 1 := by
  obtain ⟨hp,he⟩ := shape_range zero_lt_one x
  rw [cut,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp]
  exact (mul_le_of_le_one_left (norm_nonneg _) he).trans (h.cap x)

lemma LocalBound.cut_lip (h : LocalBound T K) (hr : 0 ≤ r)
    (hx : Bounded x 3) (hy : Bounded y 3) (hh : Bounded (x-y) r) :
    ‖cut T x-cut T y‖ ≤ (d+K)*r := by
  have ha : ‖((shape 1 x:ℂ)-shape 1 y)*T x‖ ≤ d*r := by
    rw [norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (h.cap _)).trans (weight_dist hh)
  have hb : ‖(shape 1 y:ℂ)*(T x-T y)‖ ≤ K*r := by
    obtain ⟨hp,he⟩ := shape_range zero_lt_one y
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp]
    exact (mul_le_of_le_one_left (norm_nonneg _) he).trans (h.lip _ _ _ hr hx hy hh)
  rw [add_mul]
  convert (norm_add_le _ _).trans (add_le_add ha hb) using 2
  simp only [cut,sub_mul,mul_sub]
  abel

lemma LocalBound.compact (h : LocalBound T K) (hc : d+K+2 ≤ exp L) :
    Amplitude (cut T) L := by
  refine ⟨h.cut_cap,fun _ => cut_support,?_⟩
  intro x y t ht he
  by_cases hs : t ≤ 1
  · have h₁ (i) : |x i| ≤ |y i|+1 := by
      have hh : |x i-y i| ≤ 1 := (he i).trans hs
      linarith only [abs_sub_abs_le_abs_sub (x i) (y i),hh]
    have h₂ (i) : |y i| ≤ |x i|+1 := by
      have hh : |y i-x i| ≤ 1 := (abs_sub_comm _ _).trans_le ((he i).trans hs)
      linarith only [abs_sub_abs_le_abs_sub (y i) (x i),hh]
    by_cases hx : Bounded x 2
    · have hx' : Bounded x 3 := fun i => (hx i).trans (by norm_num)
      have hy : Bounded y 3 := fun i => by linarith only [h₂ i,hx i]
      exact (h.cut_lip ht hx' hy he).trans (mul_le_mul_of_nonneg_right
        (by linarith only [hc]) ht)
    have hz : cut T x = 0 := by
      by_contra hn
      exact hx (fun i => (cut_support hn i).le.trans (by norm_num))
    have hw : cut T y = 0 := by
      by_contra hn
      exact hx (fun i => by linarith only [cut_support hn i,h₁ i])
    rw [hz,hw,sub_zero,norm_zero]
    positivity
  apply (norm_sub_le _ _).trans
  apply (add_le_add (h.cut_cap x) (h.cut_cap y)).trans
  exact le_trans (by linarith only [hc,h.nn,Nat.cast_nonneg (α:=ℝ) d] : 1+1 ≤ exp L)
    (le_mul_of_one_le_right (exp_pos _).le (le_of_not_ge hs))

end DD
end FourTerm
