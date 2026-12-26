module

public import FourTermBound.DVDAMissingSums
public import FourTermBound.DVDAMissing

@[expose] public section

noncomputable section
namespace FourTerm.DA
open Finset Real ShiftRoth ShiftRoth.Pair ShiftRoth.Pair.Optimize.Levels
open scoped Classical
set_option exponentiation.threshold 4096
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
variable {G : Type} [Fintype G] [AddCommGroup G]
  {Γ Λ : Finset (CharG G)} {a b L r t u α s v : ℝ} {E A C X Y : Finset G}

lemma missing_mass (sc : Scale L a) (reg : Reg Γ u) (h : Thin Γ (a^12) u v)
    {x : G} (hx : x ∈ ball Γ v) (hm : ¬Four E x) :
    exp (-L) ≤ size (misses E (ball Γ u)) / size (ball Γ u) := by
  have hp := size_pos.mpr reg.ne
  have hs := mul_nonneg (slack_pos Γ).le reg.pos.le
  have ht := disjoint_sum_count E (ball Γ u) (ball Γ (u+slack Γ*u)) x hm
    (ball_mono _ (le_add_of_nonneg_right hs)) (fun _ hy =>
      ball_add hy hx (by linarith only [h.gap (Moving.wider sc),h.reg.pos]))
  have hu : exp (-L) ≤ 1/4 := by
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [sc.large,add_one_le_exp L])
  exact hu.trans ((le_div_iff₀ hp).mpr (by linarith only [ht,reg.stable,hp]))

def ContainsBall (X : Finset G) (L a : ℝ) :=
  ∃ (Γ : Finset (CharG G)) (v : ℝ), Reg Γ v ∧
    size Γ ≤ 10^525 * L^3 ∧
    Paid (size (univ : Finset G)) (size (ball Γ v)) (10^540 * L^4 * log a) ∧
    ∀ x ∈ ball Γ v, Four X x

structure Track (X E : Finset G) (Γ : Finset (CharG G)) (L a t r : ℝ) : Prop
    extends Optimize.Levels.Progress X E Γ L a t r where
  lift : ∀ z, Four E z → Four X z

lemma Track.stop (h : Track X E Γ L a t r) (sc : Scale L a)
    (hu : Thin Γ (a^12) r u) (hv : Thin Γ (a^12) u v)
    (hit : ∀ x ∈ ball Γ v, Four E x) : ContainsBall X L a := by
  have rk := Optimize.Levels.rank_cap sc h.cap h.rank
  refine ⟨Γ,v,hv.reg,rk,Optimize.Levels.at_exit sc rk h.cap hv.reg ?_,fun x hx => h.lift _ (hit x hx)⟩
  apply (h.rad.trans (hu.cost.trans hv.cost)).relax hv.reg.pos.le
  rw [log_pow]
  norm_num
  linarith only [sc.log_nn]

end FourTerm.DA
