module

public import FourTermBound.DVDual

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

variable {b h l : ℕ}

/-- A correction whose nonzero tests have many visible diagonal coefficients. -/
def Rich (q l : ℕ) (A : Fin k → Pt a) (U : Fin m → Pt (a+k)) :=
  ∀ y z, ¬ (q:ℤ) ∣ pairing (embed A y) z → ∃ I : Fin l ↪ Fin m,
    ∀ i, ¬ (q:ℤ) ∣ pairing (U (I i)) z

lemma embed_times (A : Fin k → Pt a) (g : ℕ) (y : Pt a) :
    embed A (times g y) = times g (embed A y) := by
  funext i
  refine Fin.addCases (fun r => ?_) (fun r => ?_) i
  · simp only [embed,times,Fin.append_left]
  · rw [embed,Fin.append_right,times_linear,times,times,embed,Fin.append_right]

lemma gcd_factor {u : ℕ} {z : ℤ} (h : (q:ℤ) ∣ u * z) : (q:ℤ) ∣ (q.gcd u:ℤ) * z := by
  rw [← Int.gcd_natCast_natCast,Int.gcd_eq_gcd_ab,add_mul,mul_assoc,mul_assoc]
  exact dvd_add (dvd_mul_right _ _) (by rw [mul_left_comm]; exact dvd_mul_of_dvd_right h _)

lemma gcd_square {u : ℕ} {z : ℤ} (h : (q:ℤ) ∣ (u:ℤ)^2 * z) :
    (q:ℤ) ∣ (q.gcd u:ℤ)^2 * z := by
  rw [sq,mul_assoc] at h
  have hi := gcd_factor h
  rw [mul_left_comm] at hi
  rw [sq,mul_assoc]
  exact gcd_factor hi

def Bad (q : ℕ) (J : Fin n → Pt m) (U : Fin m → Pt n) (u : ℕ) (I : Fin l ↪ Fin m) :=
  ∃ z, Kills q J z ∧ ∀ i, ¬ (q:ℤ) ∣ u * pairing (U (I i)) z

lemma large_support {A : Fin k → Pt a} {U : Fin m → Pt (a+k)} {J : Fin (a+k) → Pt m}
    (hp : p.Prime) (ha : 0 < a) (hr : Rich (p^e) l A U)
    (hb : b < depth p e h J A) :
    ∃ I : Fin l ↪ Fin m, Bad (p^e) J U (p^b * h^2) I := by
  have hf := depth_fail hb
  unfold deep Contains at hf
  push Not at hf
  obtain ⟨y,hy⟩ := hf
  obtain ⟨z,hz,hn⟩ := separate (pow_pos hp.pos e) (z:=embed A (times (divisor p e a h b) y))
    (J:=J) (by simpa only [not_exists] using hy)
  rw [embed_times,pairing_times] at hn
  let g := p^b * (p^e).gcd h ^ 2
  have hd : g ∣ (p^e).gcd h ^ (2*a) * p^b := by
    rw [mul_comm]
    exact Nat.mul_dvd_mul_left _ (pow_dvd_pow _ (by omega))
  have ht : ¬ ((p^e:ℕ):ℤ) ∣ pairing (embed A y) (times g z) := by
    rw [pairing_comm,pairing_times,pairing_comm]
    intro hh
    exact hn (gcd_factor (hh.trans (mul_dvd_mul_right (Int.natCast_dvd_natCast.mpr hd) _)))
  obtain ⟨I,hI⟩ := hr _ _ ht
  refine ⟨I,z,hz,fun i => ?_⟩
  intro hh
  apply hI i
  unfold g
  rw [pairing_comm,pairing_times,pairing_comm,Nat.cast_mul,Nat.cast_pow _ 2,mul_assoc,mul_left_comm]
  rw [Nat.cast_mul,Nat.cast_pow _ 2,mul_assoc,mul_left_comm] at hh
  exact gcd_square hh

end CY
end FourTerm
