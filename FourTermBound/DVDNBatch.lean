module

public import FourTermBound.DVDISelect
public import FourTermBound.DVDispatch

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
attribute [local irreducible] K E B P T rank

namespace DN
variable {p d C : ℕ} {w t c δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

/-- Parameter box after all axis counts and lengths have been fixed. -/
structure Parameters (p n d : ℕ) where
  box : Box
  a : ℕ
  u : ℕ
  outputs : a ≤ d
  actual : u ≤ d*(2*pairs p+1)
  count : box.n = vars p n a u
  long : box.Long (3*B p)

namespace Parameters
variable (D : Parameters p I.n d)

lemma pos : 0 < D.box.n := by rw [D.count,vars];omega

lemma size (call : Call p C δ w t I f U) : DI.size C D.box.n t ≤ B p := by
  rw [DI.size,D.count]
  exact call.forecast.warm D.a D.u D.outputs D.actual

lemma dim (call : Call p C δ w t I f U) : (D.box.n:ℝ) ≤ B p := by
  rw [D.count]
  have h := call.forecast.base D.a D.u D.outputs D.actual
  have ht := log_nonneg ((le_div_iff₀ call.target).mpr (show 1*t ≤ 1 by simpa using call.below))
  have hg := (exp_pos _).trans_le call.forecast.gapLo
  have hh := log_nonneg ((le_div_iff₀ hg).mpr (show 1*gap p ≤ 1 by linarith only [call.forecast.gapHi]))
  linarith only [h,ht,hh,Nat.cast_nonneg (α:=ℝ) I.n,Nat.cast_nonneg (α:=ℝ) d]

end Parameters

lemma p_square (h : 100 ≤ B p) : (p:ℝ)^2 ≤ B p^2 := by
  have hp : 1 ≤ p := by
    by_contra! hh
    have he : p = 0 := by omega
    rw [B,he,Nat.cast_zero,zero_pow (by decide : (10^14:ℕ) ≠ 0)] at h
    norm_num at h
  apply pow_le_pow_left₀ (by positivity)
  rw [B]
  exact le_self_pow₀ (by exact_mod_cast hp) (by decide)

variable {α : Type} {Q : Rule α} {useful bad : α → Prop}

theorem keep (call : Call p C δ w t I f U)
    (hu : δ*t/2 ≤ Q.prob useful) (he : Q.prob bad ≤ exp (-((p:ℝ)^2))) :
    exp (-(B p^2)) ≤ Q.prob (fun i => useful i ∧ ¬ bad i) := by
  apply (exp_le_exp.mpr (neg_le_neg (p_square call.forecast.large))).trans
  apply le_trans _ (Q.discard useful bad)
  linarith only [hu,he,call.forecast.density,exp_pos (-((p:ℝ)^2))]

end DN
end FourTerm
