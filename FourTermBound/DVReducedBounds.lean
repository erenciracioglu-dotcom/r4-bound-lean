module

public import FourTermBound.DVReducedInverse

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DL
open Grid Smoothing Local FiberSum.Cover DN.LiftLaw
attribute [local irreducible] K E B P T rank
variable {χ : Type} {p C d r k o a l : ℕ} {w t δ : ℝ} {I : Box}
  {f : Pt I.n → ℝ} {U : Fiber I d} {W : Kernel d}


variable [Fintype χ]
namespace Reduced
variable (R : Reduced p w W r χ)
local notation "v" => chartWidth (B p) w


lemma smallR (i : Fin r) : Bounded (R.colR i) 2 := by
  intro j
  have h := R.pos
  rw [colR,Pi.smul_apply,smul_eq_mul,abs_mul,abs_inv,abs_of_pos h,
    inv_mul_le_iff₀ h,mul_comm]
  exact R.along i j

lemma smallS (i : χ) (hi : exp (10*B p) ≤ R.σ i) : Bounded (R.colS i) 2 := by
  intro j
  have h := R.pos
  rw [colS,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (div_pos (R.positive _) h),
    div_mul_eq_mul_div,div_le_iff₀ h]
  exact R.across i hi j

lemma liftR (i : Fin r) :
    DT.DL.Lifts W v (exp (3*E p)) (R.colR i) :=
  Or.inl (DT.DL.scale (R.axes.inside _) _)

lemma liftS (i : χ) (hi : exp (3*E p) ≤ R.σ i) :
    DT.DL.Lifts W v (exp (3*E p)) (R.colS i) := by
  obtain ⟨h,he,-⟩ := R.lift_unit i
  refine Or.inr ⟨R.σ i,h,hi,?_⟩
  convert R.axes.inside (R.axes.coords (lift h)) using 1
  funext j
  have hv := R.pos
  have hs := R.positive i
  change v*(1/R.σ i)*(R.colS i j) + (h j:ℝ) = _
  rw [colS,Pi.smul_apply,smul_eq_mul,he,Pi.sub_apply]
  unfold lift
  field_simp
  ring

lemma lipR (i : Fin r) (hb : 100 ≤ B p) :
    Lip (fun x => R.axes.coords (v • x) i) (exp (B p^10)) := by
  intro x y u hu hxy
  have hv := R.pos
  rcases hu.eq_or_lt with h|h
  · have he : x = y := funext fun j => sub_eq_zero.mp
      (abs_nonpos_iff.mp ((hxy j).trans h.ge))
    rw [he,sub_self,abs_zero]
    exact mul_nonneg (exp_pos _).le hu
  have hc := R.bound.along (u⁻¹ • (v • (x-y))) (by
    intro j
    simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul,abs_mul,abs_inv,abs_of_pos hv,
      abs_of_pos h]
    rw [inv_mul_le_iff₀ h]
    apply (mul_le_mul_of_nonneg_left (hxy j) hv.le).trans
    linarith only [mul_nonneg hv.le hu]) i
  rw [map_smul,smul_sub,map_sub,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,abs_mul,abs_inv,
    abs_of_pos h,inv_mul_le_iff₀ h] at hc
  rw [mul_comm]
  exact hc.trans (mul_le_mul_of_nonneg_left
    (exp_monotone (pow_le_pow_right₀ (by linarith only [hb] : 1 ≤ B p) (by decide : 3 ≤ 10))) hu)

end Reduced
end DL
end FourTerm
