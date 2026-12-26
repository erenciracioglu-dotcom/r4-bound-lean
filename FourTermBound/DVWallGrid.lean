module

public import FourTermBound.DVDMStrip

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local MeasureTheory
attribute [local irreducible] B P T rank E K
namespace DT
variable {p d m k C : ℕ} {w t δ : ℝ} {I : Box} {U : Fiber I d} {S : Setup p w U m k}
    {O : Outputs S} {M : Modular O} {f : Pt I.n → ℝ}



namespace Strip
variable {x : ℝ} {j : Fin I.n} {r : Vec I.n} {c : ℝ}


lemma grid (hn : (I.n:ℝ) ≤ x) (he : ∀ j, exp (x^30) ≤ I.H j)
    (r : Vec I.n) (c : ℝ) (hr : ∃ j, 1 ≤ 2*(I.n:ℝ)*|r j|) :
    avg I.sites (fun i => mask x r c (normalized I i)) ≤ (8*x+1)*eta x := by
  obtain ⟨j,hj⟩ := hr
  rw [refresh j]
  exact avg.bound I.present fun i _ => tick_avg hn hj (he j) i c

lemma aggregate (hx : 100 ≤ x) :
    2*x*((8*x+1)*eta x) ≤ exp (-(x^29)) := by
  have hu : 2*x ≤ exp (2*x) := by linarith only [add_one_le_exp (2*x)]
  apply (mul_le_mul hu (mul_le_mul_of_nonneg_right (add_one_le_exp (8*x))
    (exp_pos _).le) (mul_nonneg (by linarith only [hx]) (exp_pos _).le) (exp_pos _).le).trans
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith only [hx,power_step hx (by decide : 29 < 30),le_self_pow₀
    (show 1 ≤ x by linarith only [hx]) (by decide : (29:ℕ) ≠ 0)]

theorem total (hx : 100 ≤ x) (hn : (I.n:ℝ) ≤ x) (he : ∀ j, exp (x^30) ≤ I.H j)
    (W : Walls I.n x) :
    avg I.sites (fun i => ∑ j, mask x (W.row j) (W.c j) (normalized I i)) ≤
      exp (-(x^29)) := by
  rw [← avg.commute_sum univ I.sites (fun j i => mask x (W.row j) (W.c j) (normalized I i))]
  apply (sum_le_sum (fun j _ => grid hn he (W.row j) (W.c j) (W.live j))).trans
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hh : (W.h:ℝ) ≤ 2*(I.n:ℝ) := by exact_mod_cast W.size
  exact (mul_le_mul_of_nonneg_right (by linarith only [hh,hn] : (W.h:ℝ) ≤ 2*x)
    (mul_nonneg (by linarith only [hx]) (exp_pos _).le)).trans (aggregate hx)

end Strip
end DT
end FourTerm
