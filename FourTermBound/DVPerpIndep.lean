module

public import FourTermBound.DVCommonZeros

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

variable {V : Fin n → Pt m}

lemma primitive_entry {x : Pt m} (h : ¬ Matches p x 0) :
    ∃ i, ¬ (p:ℤ) ∣ x i := by
  rw [Matches.zero_iff] at h
  exact not_forall.mp h

lemma combine_cons (x : Pt m) (V : Fin n → Pt m) (c : Pt (n+1)) :
    combine (cons x V) c = c 0 • x + combine V (fun i => c i.succ) := by
  ext i
  simp only [combine,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [Fin.sum_univ_succ]
  simp

lemma dual_coeff {y : Pt m} {i : Fin n} (h : Matches p (linear V y) (axis i))
    (c : Pt n) : (p:ℤ) ∣ pairing (combine V c) y - c i := by
  rw [pair_linear,pairing_comm]
  simpa only [pairing_axis] using pairing_mod h c

lemma independent_add (hp : p.Prime) {x : Pt m} (hx : ¬ Matches p x 0)
    {Y : Fin n → Pt m} (hY : ∀ i, Matches p (linear V (Y i)) (axis i))
    (hy : Vanish p Y x) : Independent p (cons x V) := by
  intro c hc
  let u : Pt n := fun i => c i.succ
  rw [combine_cons] at hc
  have ht (i : Fin n) : (p:ℤ) ∣ u i := by
    have hd := pairing_div hc (Y i)
    rw [pairing_comm,pairing_add,pairing_smul] at hd
    have hh := dvd_sub (dvd_sub hd (dvd_mul_of_dvd_right (hy i) (c 0))) (dual_coeff (hY i) u)
    rw [add_sub_cancel_left] at hh
    change (p:ℤ) ∣ pairing (combine V u) (Y i) - (pairing (combine V u) (Y i) - u i) at hh
    rwa [sub_sub_cancel] at hh
  rw [Matches.zero_iff]
  intro i
  refine Fin.cases ?_ ht i
  obtain ⟨j,hj⟩ := primitive_entry hx
  have h₁ : (p:ℤ) ∣ combine V u j :=
    dvd_sum fun i _ => dvd_mul_of_dvd_left (ht i) _
  have h₂ := dvd_sub (Matches.zero_iff.mp hc j) h₁
  change (p:ℤ) ∣ c 0 * x j + combine V u j - combine V u j at h₂
  rw [add_sub_cancel_right] at h₂
  exact ((Int.prime_iff_natAbs_prime.mpr (by simpa using hp) :
    Prime (p:ℤ)).dvd_or_dvd h₂).resolve_right hj

end CY
end FourTerm
