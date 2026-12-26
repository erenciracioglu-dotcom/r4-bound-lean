module

public import FourTermBound.DVDMDiameter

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

def mask {n : ℕ} (x : ℝ) (r : Vec n) (c : ℝ) (y : Vec n) :=
  clip (2 - exp (x^30)*|height r c y|)

lemma cap (x : ℝ) (r : Vec I.n) (c : ℝ) (y : Vec I.n) :
    0 ≤ mask x r c y ∧ mask x r c y ≤ 1 := clip_cap _

lemma major {y : Vec I.n} (hy : |height r c y| ≤ eta x) : mask x r c y = 1 := by
  apply clip_one
  have he := mul_le_mul_of_nonneg_left hy (exp_pos (x^30)).le
  rw [eta,exp_neg,mul_inv_cancel₀ (exp_pos _).ne'] at he
  linarith only [he]

lemma minor (y : Vec I.n) :
    mask x r c y ≤ indicator (|height r c y| ≤ 2*eta x) := by
  unfold indicator
  split
  · exact (cap _ _ _ _).2
  next h =>
    have hh := lt_of_not_ge h
    rw [eta,exp_neg,← div_eq_mul_inv,div_lt_iff₀' (exp_pos _)] at hh
    exact (clip_zero (by linarith only [hh] :
      2-exp (x^30)*|height r c y| ≤ 0)).le

lemma lip (hb : 100 ≤ B p) {r : Vec I.n} (hr : ∑ i, |r i| ≤ exp (B p^13)) (c : ℝ) :
    Lip (mask (B p) r c) (measureLip p) := by
  intro y z a ha hh
  apply (clip_lip _ _).trans
  rw [sub_sub_sub_cancel_left,← mul_sub,abs_mul,abs_of_pos (exp_pos _)]
  apply le_trans (mul_le_mul_of_nonneg_left ((abs_abs_sub_abs_le_abs_sub _ _).trans
    (height_lip c hr z y a ha (by intro i;rw [abs_sub_comm];exact hh i))) (exp_pos _).le)
  rw [← mul_assoc,← exp_add,measureLip]
  apply mul_le_mul_of_nonneg_right _ ha
  apply exp_monotone
  linarith only [dm_power hb (by decide : 30 ≤ 10^25),dm_power hb (by decide : 13 ≤ 10^25),
    dm_long hb]

lemma tick_avg (hn : (I.n:ℝ) ≤ x) (hr : 1 ≤ 2*(I.n:ℝ)*|r j|)
    (hh : exp (x^30) ≤ I.H j) (i : Pt I.n) (c : ℝ) :
    avg (ticks I j) (fun t => mask x r c (normalized I (Function.update i j t))) ≤
      (8*x+1)*eta x := by
  let g (t : ℤ) := normalized I (Function.update i j t)
  let Y := (ticks I j).filter (fun t => |height r c (g t)| ≤ 2*eta x)
  have hx := (Nat.cast_nonneg _).trans hn
  have he : 0 < eta x := exp_pos _
  have h₀ : 0 < (I.H j:ℝ) := by exact_mod_cast I.pos j
  have hb : (Y.card:ℝ) ≤ 8*x*eta x*I.H j + 1 :=
    diameter (by positivity) fun t ht u hu =>
      bound hn hr i c t u (mem_filter.mp ht).2 (mem_filter.mp hu).2
  have ha : 1 ≤ eta x * I.H j := by
    rw [eta,exp_neg,inv_mul_eq_div,le_div_iff₀ (exp_pos _),one_mul]
    exact hh
  apply (avg.mono (fun t _ => minor (r:=r) (x:=x) (c:=c) (g t))).trans
  rw [avg,size,div_le_iff₀ h₀]
  simp only [indicator,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  change (Y.card:ℝ) ≤ _
  linarith only [hb,ha]

end Strip
end DT
end FourTerm
