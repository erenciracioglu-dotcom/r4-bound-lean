module

public import FourTermBound.DVRows
public import FourTermBound.DVSpatial
public import FourTermBound.DVSmoothScales

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Local

variable {d : ℕ} {L L' : ℝ} {f f' : Vec d → ℝ}

lemma Local.Lip.increase (h : Lip f L) (hl : L ≤ L') : Lip f L' :=
  fun x y r hr hx => (h x y r hr hx).trans (mul_le_mul_of_nonneg_right hl hr)

lemma Local.Lip.shift (h : Lip f L) (z : Vec d) : Lip (fun x => f (x+z)) L := by
  intro x y r hr hx
  apply h _ _ _ hr
  intro i
  simpa only [Pi.add_apply,add_sub_add_right_eq_sub] using hx i

lemma Local.Lip.mul (h : Lip f L) (h' : Lip f' L') (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf' : ∀ x, 0 ≤ f' x ∧ f' x ≤ 1) : Lip (fun x => f x * f' x) (L+L') := by
  intro x y r hr hx
  rw [add_mul]
  exact product_lip (hf x) (hf' y) (h x y r hr hx) (h' x y r hr hx)

lemma Local.Lip.factor (h : Lip f L) (a : ℝ) (ha : 0 ≤ a ∧ a ≤ 1) :
    Lip (fun x => f x*a) L := by
  intro x y r hr hx
  rw [← sub_mul,abs_mul,abs_of_nonneg ha.1]
  exact (mul_le_of_le_one_right (abs_nonneg _) ha.2).trans (h x y r hr hx)

lemma Local.Periodic.shift (h : Periodic f) (z : Vec d) :
    Periodic (fun x => f (x+z)) := by
  intro x y he
  apply h
  simpa only [Pi.add_apply,add_sub_add_right_eq_sub] using he

namespace Smoothing
variable {a k n : ℕ} {S : Vec a} {x r : ℝ}

structure MaskBounds (W : Vec n → Vec d → ℝ) (L : ℝ) : Prop where
  cap : ∀ y b, 0 ≤ W y b ∧ W y b ≤ 1
  stop : ∀ y b, W y b ≠ 0 → ∀ i, |b i| ≤ 1/2
  left : ∀ b, Lip (fun y => W y b) L
  right : ∀ y, Lip (W y) L

structure TestBounds (F : Vec k → ℝ) (L : ℝ) : Prop where
  cap : ∀ z, 0 ≤ F z ∧ F z ≤ 1
  periodic : Periodic F
  lip : Lip F L

def kernel (S : Vec a) (r : ℝ) (E : Fin a → Vec d → ℝ) (p : Pt a) (b : Vec d) :=
  shape r (fun i => p i/S i - E i b)

lemma kernel_lip (S : Vec a) (p : Pt a) {E : Fin a → Vec d → ℝ}
    (hr : 0 < r) (he : ∀ i, Lip (E i) L) : Lip (kernel S r E p) (a*(L/r)) := by
  intro b z u hu h
  have h' (i : Fin a) :
      |tent r (p i/S i - E i b) - tent r (p i/S i - E i z)| ≤ L/r*u := by
    apply (tent_lip hr _ _).trans
    rw [sub_sub_sub_cancel_left,abs_sub_comm,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (he i b z u hu h) hr.le
  rw [mul_assoc]
  have h₀ := prod_close univ _ _ (fun i => tent_range hr (p i/S i - E i b))
    (fun i => tent_range hr (p i/S i - E i z)) h'
  simpa only [kernel,shape,card_univ,Fintype.card_fin] using h₀

lemma mask_budget (hx : 100 ≤ x) (ha : (a:ℝ) ≤ x) :
    earlyLip x + a*(earlyLip x/shiftWidth x) ≤ localLip x := by
  have h₀ : 1 ≤ x := by linarith
  have h₁ : 1 ≤ x^100004 := one_le_pow₀ h₀
  have h₂ := power_step hx (by decide : 100004 < 100006)
  have h₃ := pow_le_pow_right₀ h₀ (by decide : 45300 ≤ 100004)
  have h₄ := le_self_pow₀ h₀ (by decide : (100004:ℕ) ≠ 0)
  rw [earlyLip,radius151,localLip,← exp_sub]
  have a' := ha.trans (h₄.trans ((le_add_of_nonneg_right zero_le_one).trans
    (add_one_le_exp _)))
  have h₅ : exp (x^100004) + a * exp (x^100004 - -(x^45300)) ≤
      exp (3*x^100004) + exp (3*x^100004) := by
    apply add_le_add (exp_monotone (by linarith only [h₁]))
    apply (mul_le_mul_of_nonneg_right a' (exp_pos _).le).trans
    rw [← exp_add]
    exact exp_monotone (by linarith only [h₃])
  apply h₅.trans
  rw [← two_mul]
  apply (mul_le_mul_of_nonneg_right (show 2 ≤ exp 1 by linarith only [add_one_le_exp 1])
    (exp_pos _).le).trans
  rw [← exp_add]
  exact exp_monotone (by linarith only [h₁,h₂])

lemma early_le (hx : 100 ≤ x) : earlyLip x ≤ localLip x :=
  exp_monotone (pow_le_pow_right₀ (by linarith only [hx]) (by decide : 100004 ≤ 100006))

def spread (W : Vec n → Vec d → ℝ) (D : Fin k → Vec d) (φ : Vec k → ℝ)
    (H : Fin a → Pt d) (S : Vec a) (E : Fin a → Vec d → ℝ) (p : Pt a)
    (A : Fin k → Vec a) (r : ℝ) : Spatial n d k :=
  ⟨fun y b => W y b * kernel S r E p b,fun z => φ (z + action A p),matrix D A H⟩

theorem spread_regular {W : Vec n → Vec d → ℝ} {φ : Vec k → ℝ} {E : Fin a → Vec d → ℝ}
    (hx : 100 ≤ x) (ha : (a:ℝ) ≤ x) (hw : MaskBounds W (earlyLip x))
    (ht : TestBounds φ (earlyLip x)) (he : ∀ i, Lip (E i) (earlyLip x))
    (D : Fin k → Vec d) (H : Fin a → Pt d) (S : Vec a) (p : Pt a) (A : Fin k → Vec a) :
    SpatialRegular (spread W D φ H S E p A (shiftWidth x)) (localLip x) := by
  have hr : 0 < shiftWidth x := exp_pos _
  have h₁ (b) : 0 ≤ kernel S (shiftWidth x) E p b ∧ kernel S (shiftWidth x) E p b ≤ 1 :=
    shape_range hr _
  constructor
  · intro y
    refine ⟨fun b => ?_,fun b h => hw.stop y b (left_ne_zero_of_mul h),?_,
      fun z => ht.cap _,ht.periodic.shift _,(ht.lip.shift _).increase (early_le hx)⟩
    · exact ⟨mul_nonneg (hw.cap y b).1 (h₁ b).1,
        (mul_le_of_le_one_right (hw.cap y b).1 (h₁ b).2).trans (hw.cap y b).2⟩
    · exact ((hw.right y).mul (kernel_lip S p hr he) (hw.cap y) h₁).increase (mask_budget hx ha)
  · exact fun b => ((hw.left b).factor _ (h₁ b)).increase (early_le hx)

end Smoothing
end FourTerm
