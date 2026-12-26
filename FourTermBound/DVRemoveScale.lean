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

variable {t : ℕ}

lemma extract_power (hp : p.Prime) {a : ℤ} (h : ¬ (p:ℤ)^e ∣ a) :
    ∃ (b : ℕ) (u : ℤ), b < e ∧ a = p^b * u ∧ ¬ (p:ℤ) ∣ u := by
  induction e generalizing a with
  | zero => simp at h
  | succ e ih =>
    by_cases hd : (p:ℤ) ∣ a
    · obtain ⟨z,rfl⟩ := hd
      rw [pow_succ',mul_dvd_mul_iff_left (by exact_mod_cast hp.ne_zero : (p:ℤ) ≠ 0)] at h
      obtain ⟨b,u,hb,rfl,hu⟩ := ih h
      exact ⟨b+1,u,by omega,by rw [pow_succ',mul_assoc],hu⟩
    · exact ⟨0,a,by omega,by simp,hd⟩

lemma weighted_times (a x : Pt n) (p : ℕ) :
    weighted a (times p x) = (p:ℤ)^2 * weighted a x := by
  simp only [weighted,times,mul_pow,mul_assoc,mul_sum]

lemma remove_scale (hp : p.Prime) {a x : Pt n} {j : Fin n} {e t : ℕ}
    (h : (p:ℤ)^(2*t+e) ∣ weighted a x)
    (hj : ¬ (p:ℤ)^(t+1) ∣ x j) :
    ∃ y, ¬ Matches p y 0 ∧ (p:ℤ)^e ∣ weighted a y := by
  induction t generalizing x with
  | zero =>
    refine ⟨x,fun he => hj ?_,by simpa using h⟩
    simpa only [Nat.zero_add,pow_one] using Matches.zero_iff.mp he j
  | succ t ih =>
    by_cases h₁ : Matches p x 0
    · obtain ⟨z,hz⟩ := match_point h₁
      rw [zero_add] at hz
      have hn : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
      rw [← hz,times,pow_succ' _ (t+1),mul_dvd_mul_iff_left hn] at hj
      rw [← hz,weighted_times,show 2*(t+1)+e = 2+(2*t+e) by omega,pow_add,
        mul_dvd_mul_iff_left (pow_ne_zero _ hn)] at h
      exact ih h hj
    · exact ⟨x,h₁,(pow_dvd_pow _ (by omega : e ≤ 2*(t+1)+e)).trans h⟩

lemma weighted_axis (a : Pt n) (i : Fin n) : weighted a (axis i) = a i := by
  simp [weighted,axis,Pi.single_apply,ite_pow,ite_mul]

lemma weighted_restrict (a : Pt n) (I : Fin t ↪ Fin n) (c : Pt t) :
    weighted a (combine (fun i => axis (I i)) c) = weighted (fun i => a (I i)) c := by
  let f := combine (fun i => axis (I i)) c
  have h (i : Fin t) : f (I i) = c i := by
    simp [f,combine,axis,Pi.single_apply,I.injective.eq_iff,mul_ite]
  have hz (i : Fin n) (hi : i ∉ univ.image I) : f i = 0 := by
    have ht (j : Fin t) : i ≠ I j := fun h => hi (mem_image.mpr ⟨j,mem_univ _,h.symm⟩)
    simp [f,combine,axis,ht]
  unfold weighted
  rw [← sum_subset (subset_univ (univ.image I)) (f:=fun i => f i^2*a i)
    (fun i _ hi => by rw [hz i hi]; simp),sum_image I.injective.injOn]
  exact sum_congr rfl fun i _ => by rw [h]

end CY
end FourTerm
