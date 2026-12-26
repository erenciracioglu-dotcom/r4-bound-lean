module

public import FourTermBound.DVParity

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


namespace Dyadic
variable {D : ℕ} {B : Finset (Pt D)}

def relation (B : Finset (Pt D)) (f : Pt D → ℤ) : Prop :=
  ∀ i, ∑ v ∈ B, f v * v i = 0

lemma Free.parity_zero (h : Free B) {f : Pt D → ℤ} (he : relation B f) (v : Pt D) (hv : v ∈ B) :
    f v % 2 = 0 := by
  have h₀ : combination B (fun w => f w) = 0 := by
    funext i
    simpa only [combination,Int.cast_sum,Int.cast_mul,Int.cast_zero,Pi.zero_apply] using
      congrArg (fun n : ℤ => (n:ZMod 2)) (he i)
  exact Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (h _ h₀ v hv))

lemma Free.half_relation (h : Free B) {f : Pt D → ℤ} (he : relation B f) :
    relation B (fun v => f v/2) := by
  intro i
  apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
  rw [mul_zero,← he i,mul_sum]
  apply sum_congr rfl
  intro v hv
  rw [← mul_assoc]
  congr 1
  have hh := h.parity_zero he v hv
  change 2 * (f v / 2) = f v
  omega

lemma Free.bounded (h : Free B) (N : ℕ) (f : Pt D → ℤ)
    (he : relation B f) (hn : ∀ v ∈ B, |f v| ≤ (N:ℤ)) : ∀ v ∈ B, f v = 0 := by
  induction N generalizing f with
  | zero =>
    intro v hv
    have hi := abs_le.mp (hn v hv)
    omega
  | succ N ih =>
    have ev := h.parity_zero he
    have hl : ∀ v ∈ B, |f v/2| ≤ (N:ℤ) := by
      intro v hv
      have a := ev v hv
      have b := abs_le.mp (hn v hv)
      rw [abs_le]
      omega
    intro v hv
    have a := ev v hv
    have b := ih _ (h.half_relation he) hl v hv
    omega

theorem Free.integer (h : Free B) {f : Pt D → ℤ} (he : relation B f) :
    ∀ v ∈ B, f v = 0 := by
  apply h.bounded (∑ v ∈ B, (f v).natAbs) f he
  intro v hv
  have ht := single_le_sum (f:=fun i => (f i).natAbs) (fun _ _ => Nat.zero_le _) hv
  rw [abs_le]
  omega

end Dyadic
end FourTerm
