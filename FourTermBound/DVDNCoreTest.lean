module

public import FourTermBound.DVDNRegion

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

/-- A DL chart cutoff at scale w, centered at the original DK
offset, which need not lie in the subspace. -/
def screen (p : ℕ) (x : Vec d) :=
  ∏ i, clip ((2/FourTerm.gap p)*(1+3*FourTerm.gap p/4-|x i|))

def barrier (p : ℕ) (w : ℝ) (U : Fiber I d) (i : Pt I.n) :=
  screen p (DM.read w U.ctr (value U.C i))

lemma screen_cap (p : ℕ) (x : Vec d) :
    0 ≤ screen p x ∧ screen p x ≤ 1 := prod_cap _ _ fun _ => clip_cap _

lemma screen_flat {x : Vec d} (hp : 0 < FourTerm.gap p)
    (h : ∀ i, |x i| ≤ 1+FourTerm.gap p/4) : screen p x = 1 := by
  apply prod_eq_one
  intro i _
  apply clip_one
  rw [div_mul_eq_mul_div,le_div_iff₀ hp]
  linarith only [h i]

lemma screen_stop {x : Vec d} (hp : 0 < FourTerm.gap p) (h : screen p x ≠ 0)
    (i : Fin d) : |x i| ≤ 1+3*FourTerm.gap p/4 := by
  by_contra! he
  apply h
  apply prod_eq_zero (mem_univ i)
  exact clip_zero (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr he.le))

lemma screen_lip (hp : 0 < FourTerm.gap p) :
    Lip (screen (d:=d) p) (d*(2/FourTerm.gap p)) := by
  apply lip_product _ (fun _ _ => clip_cap _)
  intro i x y r _ hr
  apply (clip_lip _ _).trans
  rw [← mul_sub,sub_sub_sub_cancel_left,abs_mul,abs_of_pos (by positivity : 0 < 2/FourTerm.gap p),
    abs_sub_comm |y i| |x i|]
  exact mul_le_mul_of_nonneg_left ((abs_abs_sub_abs_le_abs_sub _ _).trans (hr i)) (by positivity)

lemma screen_window (call : Call p C δ w t I f U) :
    DM.Window (screen (d:=d) p) (measureLip p) := by
  have hp := (exp_pos _).trans_le call.forecast.gapLo
  refine ⟨screen_cap p,fun x h i => (screen_stop hp h i).trans
    (by linarith only [call.forecast.gapHi]),?_⟩
  have hd := call.capacity.trans (by linarith only [add_one_le_exp (B p)] : B p ≤ exp (B p))
  have hg : 2/FourTerm.gap p ≤ exp 1/exp (-B p) :=
    (div_le_div_of_nonneg_right (by linarith only [add_one_le_exp 1] : 2 ≤ exp 1) hp.le).trans
      (div_le_div_of_nonneg_left (exp_pos _).le (exp_pos _) call.forecast.gapLo)
  intro x y r hr hs
  apply (screen_lip hp x y r hr hs).trans
  apply mul_le_mul_of_nonneg_right _ hr
  apply (mul_le_mul hd hg (by positivity) (exp_pos _).le).trans
  rw [measureLip,← exp_sub,← exp_add,exp_le_exp]
  linarith only [call.forecast.large,dm_size call.forecast.large]

end DN
end FourTerm
