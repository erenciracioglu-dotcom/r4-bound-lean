module

public import FourTermBound.DVReducedBounds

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


variable [Fintype χ] (call : Call p C δ w t I f U)
namespace Reduced
variable (R : Reduced p w U.W r χ)
local notation "v" => chartWidth (B p) w


open DT

lemma zero : U.W.mem (0:Vec d) := by intro i; simp [rowValue]

include call

lemma normal (i : χ) :
    DN.ProjectionRow U (R.code.sheet i) (R.σ i) v (B p) := by
  refine ⟨R.bound.normal i,(R.bound.sizes i).trans ?_⟩
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (exp_monotone (pow_le_pow_right₀
    (by linarith only [call.forecast.large] : 1 ≤ B p) (by decide : 3 ≤ 6))) (R.positive i).le

lemma tall : exp (3*E p) ≤ (T p:ℝ)^1000 := by
  have hb := dm_long call.forecast.large
  have hp : 0 ≤ E p := by linarith only [hb]
  have h := le_self_pow₀ (by linarith only [hb] : 1 ≤ E p) (by decide : (3:ℕ) ≠ 0)
  have hs : exp (E p^3) ≤ (T p:ℝ) := by rw [T]; exact Nat.le_ceil _
  apply le_trans _ (pow_le_pow_left₀ (exp_pos _).le hs 1000)
  rw [← exp_nat_mul,exp_le_exp]
  norm_num
  linarith only [hp,h]

lemma active : exp (10*B p) ≤ (T p:ℝ)^1000 := by
  apply le_trans _ (tall call)
  rw [exp_le_exp]
  have hb := call.forecast.large
  have h : B p^2 ≤ E p := dm_power hb (by decide)
  have hs := power_step hb (by decide : 1 < 2)
  rw [pow_one] at hs
  linarith only [hs,h,hb]

variable (u : Fin a → χ)
  (lo : ∀ i, exp (10*B p) ≤ R.σ (u i)) (hi : ∀ i, R.σ (u i) ≤ (T p:ℝ)^1000)

omit call in
lemma sqrt_bound (i : Fin a) (hl : exp (10*B p) ≤ R.σ (u i)) :
    exp (5*B p) ≤ √(R.σ (u i)) := by
  rw [← sq_le_sq₀ (exp_pos _).le (sqrt_nonneg _),sq_sqrt (R.positive _).le,
    ← exp_nat_mul]
  norm_num
  convert hl using 2
  ring

def group (call : Call p C δ w t I f U) (R : Reduced p w U.W r χ) (u : Fin a → χ)
    (lo : ∀ i, exp (10*B p) ≤ R.σ (u i)) (hi : ∀ i, R.σ (u i) ≤ (T p:ℝ)^1000) :
    DN.Sheets p w U 0 where
  a := a
  n := a*(2*pairs p+1)
  R := ⟨finProdFinEquiv,0⟩
  N i := √(R.σ (u i))
  H i := R.code.sheet (u i)
  e i := DN.coordinate v (R.code.sheet (u i)) (R.σ (u i))
  size i := R.sqrt_bound u i (lo i)
  limit i := by rw [sq_sqrt (R.positive _).le]; exact hi i
  origin := rfl
  coord x _ _ i := by
    have he := (R.normal call (u i)).coordinates call R.pos (H:=fun j => R.code.sheet (u j))
      (S:=DJ.squares (fun j => √(R.σ (u j)))) i rfl
      (sq_sqrt (R.positive _).le) ⟨0,zero⟩ x
    simp only [DJ.squares,sq_sqrt (R.positive _).le] at he ⊢
    exact he
  lip i := (R.normal call (u i)).lip R.pos (R.positive _)
    (exp_monotone (pow_le_pow_right₀ (by linarith only [call.forecast.large]) (by decide : 6 ≤ 250)))

end Reduced
end DL
end FourTerm
