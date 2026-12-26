module

public import FourTermBound.DVNine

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

lemma no_div_product (hp : p.Prime) {x y : ℤ} (hx : ¬ (p:ℤ) ∣ x) (hy : ¬ (p:ℤ) ∣ y) :
    ¬ (p:ℤ) ∣ x*y := fun h =>
  hy (((Int.prime_iff_natAbs_prime.mpr (by simpa using hp) : Prime (p:ℤ)).dvd_or_dvd h).resolve_left hx)

lemma lift_digit (hp : p.Prime) {d x : ℤ} (hd : ¬ (p:ℤ) ∣ d) (hx : (p:ℤ)^e ∣ x) :
    ∃ u : ℤ, (p:ℤ)^(e+1) ∣ x + p^e * u * d := by
  obtain ⟨c,hc⟩ := unit_inv hp hd
  obtain ⟨t,rfl⟩ := hx
  refine ⟨-(t*c),?_⟩
  rw [pow_succ,show (p:ℤ)^e * t + p^e * -(t*c) * d =
    p^e * (-t * (d*c - 1)) by ring]
  exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right hc _)

lemma lift_root_step (hp : p.Prime) {s : ℕ} {a d b x : ℤ}
    (hd : ¬ (p:ℤ) ∣ d) (he : (p:ℤ)^s*d = 2*a) (hs : 2*s+1 ≤ e)
    (hx : ¬ (p:ℤ) ∣ x) (hz : (p:ℤ)^e ∣ x^2*a+b) :
    ∃ y : ℤ, ¬ (p:ℤ) ∣ y ∧ (p:ℤ)^(e+1) ∣ y^2*a+b := by
  obtain ⟨u,hu⟩ := lift_digit hp (no_div_product hp hx hd) hz
  refine ⟨x + p^(e-s) * u,?_,?_⟩
  · intro h
    have hh := dvd_mul_of_dvd_left (dvd_pow_self (p:ℤ) (show e-s ≠ 0 by omega)) u
    exact hx (by simpa only [add_sub_cancel_right] using dvd_sub h hh)
  · have h₁ : (p:ℤ)^e * u * (x*d) = p^(e-s)*u * (x*(2*a)) := by
      rw [← he,← show (p:ℤ)^(e-s)*p^s = p^e by rw [← pow_add,Nat.sub_add_cancel (by omega)]]
      ring
    have h₂ : (p:ℤ)^(e+1) ∣ (p^(e-s))^2 * u^2 * a :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by
        rw [← pow_mul]
        exact pow_dvd_pow _ (by omega)) _) _
    rw [h₁] at hu
    convert dvd_add hu h₂ using 1
    ring

theorem lift_root (hp : p.Prime) {s : ℕ} {a d b : ℤ} (hd : ¬ (p:ℤ) ∣ d)
    (he : (p:ℤ)^s*d = 2*a) (hz : (p:ℤ)^(2*s+1) ∣ a+b) (e : ℕ) :
    ∃ y : ℤ, ¬ (p:ℤ) ∣ y ∧ (p:ℤ)^e ∣ y^2*a+b := by
  induction e with
  | zero => exact ⟨1,by exact_mod_cast hp.not_dvd_one,by simp⟩
  | succ e ih =>
    by_cases h : 2*s+1 ≤ e
    · obtain ⟨x,hx,ht⟩ := ih
      exact lift_root_step hp hd he h hx ht
    · exact ⟨1,by exact_mod_cast hp.not_dvd_one,by
        simpa using (pow_dvd_pow (p:ℤ) (show e+1 ≤ 2*s+1 by omega)).trans hz⟩

end CY
end FourTerm
