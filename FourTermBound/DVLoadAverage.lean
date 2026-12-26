module

public import FourTermBound.DVCubeAvg
public import FourTermBound.DVMomentPlan

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing
namespace DQ
variable {j s n a d k p e q r : ℕ} {D : System j s n a d k} {W : Inverse D} {x : ℝ}

attribute [local irreducible] B rank


variable {z : ℝ}

lemma marked_mean {F : Pt j → ℝ} (hp : 0 < q) (hc : Cyclic q F) (y : Pt j) :
    avg (cube j q) (fun x => (if Matches q y x then 1 else 0) * F x) =
      F y / (q:ℝ)^j := by
  apply Eq.trans _ (match_avg hp y (F y))
  apply avg.congr
  intro x _
  by_cases h : Matches q y x
  · rw [ite_eq_left h,ite_eq_left h.symm,one_mul,hc _ _ h]
  rw [ite_eq_right h,ite_eq_right (fun hx => h hx.symm),zero_mul]

lemma both_mean {F : Pt j → Pt a → ℝ} (hp : 0 < q)
    (hc : ∀ x x' m m', Matches q x x' → Matches q m m' → F x m = F x' m') (y : Pt j) (z : Pt a) :
    (q:ℝ)^(j+a) * (avg (cube j q) fun x => avg (cube a q) fun m =>
      (if Matches q y x ∧ Matches q z m then 1 else 0) * F x m) = F y z := by
  have he (x) : (avg (cube a q) fun m =>
        (if Matches q y x ∧ Matches q z m then 1 else 0) * F x m) =
      (if Matches q y x then 1 else 0) * (F x z/(q:ℝ)^a) := by
    by_cases h : Matches q y x
    · simp only [h,true_and,ite_true,one_mul]
      exact marked_mean hp (fun _ _ h => hc _ _ _ _ (Matches.same _ x) h) z
    simp [h,avg.const (cube_nonempty a hp)]
  have hl : Cyclic q (fun x => F x z / (q:ℝ)^a) :=
    fun _ _ h => congrArg (· / (q:ℝ)^a) (hc _ _ _ _ h (Matches.same _ _))
  simp_rw [he]
  rw [marked_mean hp hl,pow_add]
  field_simp

namespace System
variable (D : System j s n a d k)

theorem load_mean {F : Pt j → Pt a → ℝ}
    (hc : ∀ x x' m m', Matches D.M x x' → Matches D.M m m' → F x m = F x' m')
    (u : Pt s) (v : Pt n) :
    (avg (cube j D.M) fun x => avg (cube a D.M) fun m => D.load x m u v * F x m) =
    avg D.inputs.support fun r => F (D.site r u v) (D.output r u v) := by
  simp only [load,filterMean,mul_assoc,← avg.mul_right]
  simp_rw [avg.mul]
  simp_rw [avg.commute (cube a D.M) D.inputs.support]
  rw [avg.commute (cube j D.M) D.inputs.support,← avg.mul]
  apply avg.congr
  intro r _
  exact both_mean D.positive hc _ _

end System
end DQ
end FourTerm
