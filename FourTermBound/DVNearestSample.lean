module

public import FourTermBound.DVMarkGrid
public import FourTermBound.DVLeftCompact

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

open MeasureTheory CX
variable {q : ℕ}

open DS


open LiftLaw
namespace Segment
variable (J : Segment A b) (R : Drawn A)

open Parts
variable (Z : Window A) (L : Right Z) (hg : R.Good) (G : Factors Z.outputs)
  (a₁ : Pt I.n → ℝ) (N : Finset (Pt I.n → ℝ)) {M : ℕ}

open Menu DQ

variable (Y : Finset (SiteMaps Z)) {H : ℝ}
  (z z' : Mark A)



open Stretch
namespace Mark



variable (call : Call p C δ w t I f U)

include call in
lemma source_mesh :
    (Z.V.step:ℝ)/(T p:ℝ) ≤ 2/(pieces (Menu.cost p w):ℝ) := by
  have ht := final_cost A.big w
  have hb := (budget_ge p w).trans (final_large A.big w).1
  have hm := (exp_monotone (le_self_pow₀
    (by linarith only [A.big,hb] : 1 ≤ finalBudget p w) (by decide : (20000:ℕ) ≠ 0))).trans
      (final_allow call A.big).2
  have hh := enough_time call hm ht.partition
  have hx : (1:ℝ) ≤ pieces (Menu.cost p w) :=
    by exact_mod_cast (show 1 ≤ pieces (Menu.cost p w) by linarith only [ht.many])
  rw [div_le_div_iff₀ (time_pos p) (zero_lt_one.trans_le hx)]
  exact (mul_le_mul Z.fits.step (le_self_pow₀ hx (by decide : 4 ≠ 0)) (Nat.cast_nonneg _)
    (exp_pos _).le).trans (hh.trans (by linarith only [time_pos p]))

include call in
lemma nearby_sample (hz : inside z (source Z)) :
    ∃ r, swapped z r ∈ Z.V.support ∧
      Near 1 (pieces (Menu.cost p w)) z (atSample A (swapped z r)) := by
  obtain ⟨r,hr,he⟩ := select_raw (source Z) z hz
  refine ⟨r,swapped_mem (source Z) z r hz hr,?_⟩
  rw [Near,swapped_u,swapped_v,swapped_t]
  have h₁ (x : ℤ) (h : ℕ) : closeAt 1 (pieces (Menu.cost p w)) h x x := by
    rw [closeAt,sub_self,sub_self,abs_zero]
    exact ⟨dvd_zero _,by positivity,fun _ => rfl⟩
  exact ⟨⟨fun i => by rw [Nat.cast_one];exact one_dvd _,
    fun i => (he i).trans (source_mesh Z call)⟩,fun _ => h₁ _ _,fun _ => h₁ _ _⟩

lemma max_bound {H a c : ℝ} (h : 100 ≤ H) (ha : |a| ≤ exp H / 2)
    (hc : (steps H:ℝ) * |a-c| ≤ 10*|c|) : |c| ≤ exp H := by
  have ht : 20 ≤ (steps H:ℝ) := le_trans
    (by linarith only [h,add_one_le_exp (30*H)] : 20 ≤ exp (30*H)) (Nat.le_ceil _)
  linarith only [ha,hc,abs_sub_abs_le_abs_sub c a,abs_sub_comm a c,
    mul_le_mul_of_nonneg_right ht (abs_nonneg (a-c))]

end Mark

end Segment
end DN
end FourTerm
