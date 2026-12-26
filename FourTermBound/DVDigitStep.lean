module

public import FourTermBound.DVDiagonal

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

variable {b : ℕ} {A B : Fin m → Pt n}

def adjust (A B : Fin m → Pt n) (v : Pt m) (i : Fin m) := A i + v i • B i

lemma next_digit (e b : ℕ) (hp : 0 < p) {v x z : Pt m} (h : Matches (p^(b+1+1))
    (v + times p z) x) (y : Pt n)
    (ht : ∀ i, (p:ℤ)^e ∣ pairing (A i) y + x i * pairing (B i) y ∧
      ¬ (p:ℤ)^e ∣ p^(b+1) * pairing (B i) y) :
    Possible p e b (adjust A B v) (fun i => times p (B i)) z := by
  have hh := h.mod (dvd_pow_self _ (Nat.succ_ne_zero _))
  have hv : Matches p x v := hh.symm.trans (by
    simpa only [add_zero] using (Matches.same p v).add (times_zero p z))
  obtain ⟨w,hw⟩ := match_point hv
  rw [← hw,pow_succ' p (b+1)] at h
  have hw' : Matches (p^(b+1)) z w := by
    apply (times_iff hp).mp
    rw [add_comm v,add_comm v] at h
    exact h.cancel
  refine ⟨y,w,hw',fun i => ?_⟩
  rw [adjust,pairing_add,pairing_smul,pairing_times]
  have h₁ := (ht i).1
  rw [← hw,Pi.add_apply,times,add_mul,mul_assoc,mul_left_comm (p:ℤ),← add_assoc] at h₁
  exact ⟨h₁,by simpa only [pow_succ,mul_assoc] using (ht i).2⟩

lemma quotient_mem {z v : Pt m} (hv : v ∈ cube m p)
    (hu : v + times p z ∈ cube m (p*q)) : z ∈ cube m q := by
  apply cube_mem.mpr
  intro i
  obtain ⟨h₁,h₂⟩ := cube_mem.mp hv i
  obtain ⟨h₃,h₄⟩ := cube_mem.mp hu i
  rw [Pi.add_apply,times] at h₃ h₄
  rw [Nat.cast_mul] at h₄
  constructor
  · by_contra! hz
    have hh := mul_le_mul_of_nonneg_left (show z i ≤ -1 by omega) (Int.natCast_nonneg p)
    omega
  · by_contra! hz
    have hh := mul_le_mul_of_nonneg_left hz (Int.natCast_nonneg p)
    omega

end CY
end FourTerm
