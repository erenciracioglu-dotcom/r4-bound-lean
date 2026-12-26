module

public import FourTermBound.DVFaceSheets

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DN
variable {p d C : ℕ} {w t c δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

variable {n a l m : ℕ} {b : ℝ}

open DT

variable {A : Chart p w U}

open Cubes Cubes.Count
variable {j q : ℕ} {V : Progressions A.total} {s : ℝ}

namespace LiftLaw
variable (call : Call p C δ w t I f U)

variable {Q : ℕ} {x y : Pt I.n} {h : ℝ} {e : Assign A j q}

variable {u : Vectors A j}
def phaseSite (A : Chart p w U) (P : Series.Bundle (Axis A) j)
    (u : Vectors A j) (s : Face j) (x : Pt I.n) :=
  P.phaseAt u (contribution A s x)

lemma phaseSite_norm (P : Series.Bundle (Axis A) j) (s : Face j) :
    ‖phaseSite A P u s x‖ = 1 := Series.Bundle.phase_norm _ _ _

lemma at_observed (P : Series.Bundle (Axis A) j) (X : Table I.n j) :
    P.phaseAt u (observed A X) =
      ∏ s, phaseSite A P u s (Cubes.point (rows X) s) :=
  Series.Bundle.phase_sum _ _ _

lemma price_site (hb : 100 ≤ b) :
    exp (b^33)*(4*exp (b^6)) ≤ exp (b^35) := by
  have hb' : 1 ≤ b := by linarith
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (show 4 ≤ exp b by linarith only [hb,add_one_le_exp b]) (exp_pos _).le) (exp_pos _).le).trans
  rw [← exp_add,← exp_add]
  exact exp_monotone (by
    linarith only [hb',le_self_pow₀ hb' (by decide : (33:ℕ) ≠ 0),
      pow_le_pow_right₀ hb' (by decide : 6 ≤ 33),power_step hb (by decide : 33 < 35)])

include call in
theorem site_move (H : DualBounds A b) (hb : 100 ≤ b)
    (hu : (factors A V e b).Motion u Q (exp (b^33))) (s : Face j)
    (hQ : matchesAt A Q x y) (hh : 0 ≤ h)
    (hm : ∀ i, |normalizedError A x i-normalizedError A y i| ≤ h) :
    ‖phaseSite A (factors A V e b) u s x - phaseSite A (factors A V e b) u s y‖ ≤
      exp (b^35)*h := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (price_site hb) hh)
  rw [mul_assoc (exp _)]
  apply hu _ _ _ (by positivity) (contributes hQ s)
  exact contribution_cost call H hh hm s

lemma coarsen {r : ℕ} (hq : q ∣ r) (hm : matchesAt A r x y) : matchesAt A q x y := by
  have he (a b : ℤ) (h : (a:ZMod r) = b) : (a:ZMod q) = b := by
    rw [← sub_eq_zero,← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact dvd_trans (by exact_mod_cast hq : (q:ℤ) ∣ r)
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by rw [Int.cast_sub,h,sub_self]))
  exact ⟨fun _ => he _ _ (hm.1 _),fun _ => he _ _ (hm.2 _)⟩

end LiftLaw
end DN
end FourTerm
