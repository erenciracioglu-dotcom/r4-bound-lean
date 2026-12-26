module

public import FourTermBound.DVDiagonal
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.Int.Basic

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

theorem strip_factors (hp : p.Prime) {A B x : ℤ} (h : (p:ℤ)^e ∣ A + x * B)
    (hn : ¬ (p:ℤ)^e ∣ B) :
    ∃ g a b : ℤ, g ≠ 0 ∧ A = g*a ∧ B = g*b ∧ (p:ℤ) ∣ a + x*b ∧ ¬ (p:ℤ) ∣ b := by
  induction e generalizing A B with
  | zero => simp at hn
  | succ e ih =>
    have h₁ := (dvd_pow_self (p:ℤ) (Nat.succ_ne_zero e)).trans h
    by_cases hb : (p:ℤ) ∣ B
    · have ha : (p:ℤ) ∣ A := by simpa using dvd_sub h₁ (dvd_mul_of_dvd_right hb x)
      obtain ⟨a,rfl⟩ := ha
      obtain ⟨b,rfl⟩ := hb
      have hp' : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
      rw [pow_succ',mul_left_comm x,← mul_add,mul_dvd_mul_iff_left hp'] at h
      rw [pow_succ',mul_dvd_mul_iff_left hp'] at hn
      obtain ⟨g,u,v,hg,hu,hv,h₀,h₁⟩ := ih h hn
      exact ⟨p*g,u,v,mul_ne_zero hp' hg,by rw [hu,mul_assoc],by rw [hv,mul_assoc],h₀,h₁⟩
    · exact ⟨1,A,B,one_ne_zero,(one_mul _).symm,(one_mul _).symm,h₁,hb⟩

def probe (p : ℕ) (a b u : ℤ) := b^(p-1) - (a + u*b)^(p-1)

lemma probe_scale (p : ℕ) (g a b u : ℤ) :
    probe p (g*a) (g*b) u = g^(p-1) * probe p a b u := by
  rw [probe,probe,mul_left_comm u,← mul_add,mul_pow,mul_pow,mul_sub]

lemma probe_hit (hp : p.Prime) {a b u : ℤ} (hb : ¬ (p:ℤ) ∣ b)
    (hu : (p:ℤ) ∣ a + u*b) : (probe p a b u : ZMod p) = 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hb' : (b:ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hb
  rw [probe,Int.cast_sub,Int.cast_pow,Int.cast_pow,ZMod.pow_card_sub_one_eq_one hb',
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hu,zero_pow (by have := hp.two_le; omega),sub_zero]

lemma probe_miss (hp : p.Prime) {a b u : ℤ} (hb : ¬ (p:ℤ) ∣ b)
    (hu : ¬ (p:ℤ) ∣ a + u*b) : (probe p a b u : ZMod p) = 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hb' : (b:ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hb
  have hu' : ((a+u*b:ℤ):ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hu
  rw [probe,Int.cast_sub,Int.cast_pow,Int.cast_pow,ZMod.pow_card_sub_one_eq_one hb',
    ZMod.pow_card_sub_one_eq_one hu',sub_self]

def detector (p : ℕ) (a b u : Pt n) := ∏ i, probe p (a i) (b i) (u i)

lemma detector_scale (p : ℕ) (g a b u : Pt n) :
    detector p (fun i => g i * a i) (fun i => g i * b i) u =
      (∏ i, (g i)^(p-1)) * detector p a b u := by
  simp only [detector,probe_scale,prod_mul_distrib]

lemma detector_orthogonal (hp : p.Prime) {a b x y : Pt n}
    (hx : x ∈ cube n p) (hy : y ∈ cube n p)
    (hb : ∀ i, ¬ (p:ℤ) ∣ b i) (ha : ∀ i, (p:ℤ) ∣ a i + x i*b i) :
    (detector p a b y : ZMod p) = if x = y then 1 else 0 := by
  rw [detector,Int.cast_prod]
  split
  · next h =>
    subst y
    exact prod_eq_one fun i _ => probe_hit hp (hb i) (ha i)
  · next h =>
    have hn : ¬ Matches p x y := fun he => h (cube_unique hx hy he)
    unfold Matches at hn
    push Not at hn
    obtain ⟨i,hi⟩ := hn
    apply prod_eq_zero (mem_univ i)
    apply probe_miss hp (hb i)
    intro he
    have hd := dvd_sub (ha i) he
    rw [add_sub_add_left_eq_sub,← sub_mul] at hd
    have ht : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    exact hi ((ht.dvd_or_dvd hd).resolve_right (hb i))

end CY
end FourTerm
