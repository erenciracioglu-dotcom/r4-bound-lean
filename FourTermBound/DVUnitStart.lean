module

public import FourTermBound.DVRootLift

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing
namespace CY
open DQ
variable {j s n a d k m p e q : ℕ} {D : System j s n a d k} {W : Inverse D}

open _root_.Polynomial

lemma odd_units (hp : p.Prime) (h₂ : p ≠ 2) {a b c : ℤ}
    (hb : ¬ (p:ℤ) ∣ b) (hc : ¬ (p:ℤ) ∣ c) :
    ∃ x y : ℤ, (p:ℤ) ∣ a + (x^2 * b + y^2 * c) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hb' : (b:ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hb
  have hc' : (c:ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hc
  have hf : (C (b:ZMod p) * X^2).degree = 2 := by
    simpa only [Nat.cast_ofNat] using degree_C_mul_X_pow 2 hb'
  have hg : (C (c:ZMod p) * X^2 - C (-(a:ZMod p))).degree = 2 := by
    have he : (C (c:ZMod p) * X^2).degree = 2 := by
      simpa only [Nat.cast_ofNat] using degree_C_mul_X_pow 2 hc'
    rw [degree_sub_C (by rw [he]; norm_num),he]
  have ho : Fintype.card (ZMod p) % 2 = 1 := by
    rw [ZMod.card]
    exact hp.eq_two_or_odd.resolve_left h₂
  obtain ⟨x,y,he⟩ := FiniteField.exists_root_sum_quadratic hf hg ho
  refine ⟨x.val,y.val,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
  simp only [eval_mul,eval_C,eval_pow,eval_X,eval_sub,sub_neg_eq_add] at he
  push_cast
  rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
  convert he using 1
  ring

lemma eight_last {x a : ℤ} (hx : 4 ∣ x) (ha : ¬ 2 ∣ a) :
    ∃ t : ℤ, 8 ∣ x + t^2*a := by
  by_cases h : 8 ∣ x
  · exact ⟨0,by simpa using h⟩
  · exact ⟨2,by norm_num; omega⟩

lemma even_units {a b c d z : ℤ} (ha : ¬ 2 ∣ a) (hb : ¬ 2 ∣ b) (hc : ¬ 2 ∣ c)
    (hd : ¬ 2 ∣ d) (hz : ¬ 2 ∣ z) :
    ∃ w x y t : ℤ, 8 ∣ a + (w^2*b + x^2*c + y^2*d + t^2*z) := by
  have h : ∃ w x y : ℤ, 4 ∣ a + (w^2*b + x^2*c + y^2*d) := by
    by_cases h₁ : 4 ∣ a+b
    · exact ⟨1,0,0,by simpa using h₁⟩
    by_cases h₂ : 4 ∣ a+c
    · exact ⟨0,1,0,by simpa using h₂⟩
    by_cases h₃ : 4 ∣ a+d
    · exact ⟨0,0,1,by simpa using h₃⟩
    exact ⟨1,1,1,by norm_num; omega⟩
  obtain ⟨w,x,y,h⟩ := h
  obtain ⟨t,ht⟩ := eight_last h hz
  exact ⟨w,x,y,t,by rwa [← add_assoc]⟩

end CY
end FourTerm
