module

public import FourTermBound.DVBeforeTransport
public import FourTermBound.DVLeftBound

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local MeasureTheory
attribute [local irreducible] B P T rank E
namespace DT
variable {p d m k C : ℕ} {w t δ : ℝ} {I : Box} {U : Fiber I d} {S : Setup p w U m k}
    {O : Outputs S} {M : Modular O} {f : Pt I.n → ℝ}

open CX


def reserveLip (p : ℕ) := exp (E p / 100)

structure PriceBounds (x V : ℝ) : Prop where
  size : 2 ≤ V
  data : x ≤ V
  vert : exp x ≤ V
  inv : (radius x)⁻¹ ≤ V
  tent : ∀ a : ℕ, (a:ℝ) ≤ x → ((radius x)⁻¹)^a ≤ V

lemma lip_room (hx : 100 ≤ B p) : 100 * B p^81 ≤ E p := by
  rw [E]
  have h₀ : 1 ≤ B p := by linarith only [hx]
  apply le_trans (mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ B p^81))
  rw [← pow_succ']
  exact pow_le_pow_right₀ h₀ (by decide)

lemma priceBounds (hx : 100 ≤ B p) : PriceBounds (B p) (reserveLip p) := by
  have h₀ : 1 ≤ B p := by linarith only [hx]
  have h : B p^81 ≤ E p / 100 := (le_div_iff₀' (by norm_num : (0:ℝ) < 100)).mpr (lip_room hx)
  have he : exp (B p) ≤ reserveLip p :=
    exp_monotone ((le_self_pow₀ h₀ (by decide : (81:ℕ) ≠ 0)).trans h)
  have hd : B p ≤ reserveLip p := (by linarith only [add_one_le_exp (B p)] : B p ≤ exp (B p)).trans he
  refine ⟨by linarith only [hd,hx],hd,he,?_,?_⟩
  · rw [radius,exp_neg,inv_inv]
    exact exp_monotone ((pow_le_pow_right₀ h₀ (by decide : 80 ≤ 81)).trans h)
  intro a ha
  rw [radius,exp_neg,inv_inv,← Real.exp_nat_mul]
  apply exp_monotone
  apply le_trans _ h
  rw [pow_succ' (B p) 80]
  exact mul_le_mul_of_nonneg_right ha (by positivity)

lemma PriceBounds.left_bound {x V : ℝ} (h : PriceBounds x V) (hx : 0 ≤ x) :
    leftPrice x V * V ≤ V^10 := by
  have h₀ : 1 ≤ V := by linarith only [h.size]
  have hp : 0 ≤ V := zero_le_one.trans h₀
  have h₁ : 1+V ≤ V^2 := by nlinarith only [h.size]
  have h₂ : x^2*exp x*(1+V) ≤ V^5 := by
    apply (mul_le_mul (mul_le_mul (pow_le_pow_left₀ hx h.data 2) h.vert
      (exp_pos _).le (sq_nonneg _)) h₁ (by positivity) (by positivity)).trans
    exact le_of_eq (by ring)
  have h₃ : 1+x^2*exp x*(1+V) ≤ V^6 := by
    rw [pow_succ V 5]
    linarith only [h₂,one_le_pow₀ (n:=5) h₀,
      mul_le_mul_of_nonneg_left h.size (pow_nonneg hp 5)]
  unfold leftPrice
  apply (mul_le_mul_of_nonneg_right (mul_le_mul h.vert h₃ (by positivity) hp) hp).trans
  rw [show V*V^6*V = V^8 by ring]
  exact pow_le_pow_right₀ h₀ (by decide)

lemma reserve_ok (hx : 100 ≤ B p) : reserveLip p^20 + reserveLip p^20 ≤ exp (E p) := by
  have ht := priceBounds hx
  have h₀ : 1 ≤ reserveLip p := by linarith only [ht.size]
  rw [← two_mul]
  apply (mul_le_mul_of_nonneg_right ht.size (by positivity : 0 ≤ reserveLip p^20)).trans
  rw [← pow_succ']
  apply le_trans (pow_le_pow_right₀ h₀ (by decide : 21 ≤ 100))
  rw [reserveLip,← Real.exp_nat_mul]
  norm_num
  linarith

end DT
end FourTerm
