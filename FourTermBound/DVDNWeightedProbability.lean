module

public import FourTermBound.DVDNDistribution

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

lemma expanded_error {M x y : ℝ} (call : Call p C δ w t I f U) (h : |M-1| ≤ tol p)
    (he : |x/4-y/4| ≤ tol p) (hy : |y| ≤ 1) : |x/M-y| ≤ exp (-(P p^7)) := by
  have hM := safe_mass call h
  have hp : 0 < M := by linarith only [hM]
  have ht : |x-y*M| ≤ 5*tol p := by
    rw [show x-y*M = x-y-y*(M-1) by ring]
    apply (abs_sub _ _).trans
    rw [abs_mul]
    rw [← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)] at he
    linarith only [he,(mul_le_of_le_one_left (abs_nonneg _) hy).trans h]
  have hh : 10*tol p ≤ exp (-(P p^7)) := by
    rw [tol]
    apply (mul_le_mul_of_nonneg_right
      (show 10 ≤ exp 10 by linarith only [add_one_le_exp 10]) (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp]
    linarith only [power_step (by linarith only [call.high_P] : 100 ≤ P p) (by decide : 7 < 12),
      one_le_pow₀ (by linarith only [call.high_P] : 1 ≤ P p) (n:=7)]
  apply le_trans _ hh
  rw [show x/M-y = (x-y*M)/M by field_simp,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  linarith only [ht,mul_le_mul_of_nonneg_left hM (show 0 ≤ tol p from (exp_pos _).le)]

namespace LiftLaw
variable (H : LiftLaw A) (call : Call p C δ w t I f U) {q : ℕ}

theorem spatial_event (hq : 0 < q) (hq' : q ≤ T p)
    (R : DQ.Random.Table q I.n (width p) → Prop) :
    |(H.law call).prob (fun L => R (A.residue q L.R.inputs)) -
      (A.prior call).prob (fun u => R (A.residue q u))| ≤ exp (-(P p^7)) := by
  let g (u : Inputs A) : ℝ := if R (A.residue q u) then 1 else 0
  have hg (u) : |g u| ≤ 1 := by unfold g; split <;> norm_num
  have hp (X Y V : Seed A) : g (X+q • V,Y) = g (X,Y) := by unfold g; rw [A.stable]
  have he := A.prior_residue call (by decide) (free_cover call) H.regular H.total hq hq' g hg hp
  rw [one_mul] at he
  have hn : 0 ≤ (A.prior call).apply g :=
    (A.prior call).nonneg (by intro u _; unfold g; split <;> norm_num)
  have hu : |(A.prior call).apply g| ≤ 1 := by
    rw [abs_of_nonneg hn]
    exact (A.prior call).cap zero_le_one (fun u _ => (le_abs_self _).trans (hg u))
  have hx := tilt_error call (H.normalization call) he hu
  rw [← H.spatial call g] at hx
  simpa only [Rule.prob,g] using hx

theorem lift_event (hq : 0 < q) (hq' : q ≤ T p) {E : A.Coeff → Prop} (he : A.Depends q E)
    {v : ℝ} (hv : |v| ≤ 1) (hm : DM.ShiftMean (A.mask H.density E) (v/4)) :
    |(H.law call).prob (fun L => E (A.coefficients call L.R.inputs)) - v| ≤ exp (-(P p^7)) := by
  let g (u : Inputs A) : ℝ := if E (A.coefficients call u) then 1 else 0
  have h := A.prior_coefficient call (by positivity) (Chart.modulus_room call hq')
    (A.regular_mask H.regular H.chart he) hm
  have eq (u : Inputs A) : A.mask H.density E (A.coefficients call u) =
      (1/4) * (g u * H.density (A.coefficients call u)) := by
    unfold Chart.mask g
    split <;> ring
  simp_rw [eq] at h
  rw [Rule.mul,one_div,inv_mul_eq_div] at h
  have hh := expanded_error call (H.normalization call) h hv
  rw [← H.spatial call g] at hh
  simpa only [Rule.prob,g] using hh

end LiftLaw
end DN
end FourTerm
