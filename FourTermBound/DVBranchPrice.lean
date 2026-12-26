module

public import FourTermBound.DVBranchSlice
public import FourTermBound.DVWeightMenu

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
variable {J : Segment A b} {R : Drawn A} (h : RealSize p A.a)

open Cubes Cubes.Count
variable (x : Pt I.n) (u : Pt A.small.n) (v : Pt A.large.n)

open LiftLaw.ScalarWeight
variable (call : Call p C δ w t I f U) {r : ℝ}
    {V : Progressions A.total} {W : Table I.n 0 → ℂ}

variable {a₁ a₂ c₁ c₂ t₀ : ℝ} {l₁ l₂ l₃ : ℕ}

variable {x' y' : Pt I.n}

namespace Smooth
variable (S : J.Smooth R (b^3))

variable (G : DQ.Branch (J.raw R)) (e : Assign A 0 (modulusOf J R G))

include call in
lemma tag_count [NeZero (modulusOf J R G)] (hg : (G.g:ℝ) ≤ exp ((b^3)^25)) :
    (Fintype.card (Assign A 0 (modulusOf J R G)):ℝ) ≤ exp (b^77) := by
  have hd : (A.actual:ℝ) ≤ b := (Nat.cast_le.mpr (show A.actual ≤ A.total by
    unfold Chart.total;omega)).trans ((A.parameters.dim call).trans J.room)
  rw [← Nat.card_eq_fintype_card,Assign,Nat.card_fun,Nat.card_fun,Nat.card_zmod,
    Nat.card_eq_fintype_card (α:=Var 0),Nat.card_eq_fintype_card (α:=Fin A.actual),
    Fintype.card_option,Fintype.card_fin,Fintype.card_fin,zero_add,pow_one,Nat.cast_pow]
  apply (pow_le_pow_left₀ (Nat.cast_nonneg _) (modulus_cost G hg) _).trans
  rw [← exp_nat_mul,exp_le_exp,show b^77 = b*b^76 by ring]
  exact mul_le_mul_of_nonneg_right hd (by positivity)

lemma count_cost (hb : 100 ≤ b) {n : ℕ} (hn : (n:ℝ) ≤ exp (b^77)) :
    (n:ℝ)*exp ((b^14)^58) ≤ exp (b^850) ∧
    (n:ℝ)*exp (-((b^14)^13)) ≤ exp (-(b^170)) := by
  rw [← pow_mul,← pow_mul]
  exact ⟨(mul_le_mul_of_nonneg_right hn (exp_pos _).le).trans (two_cost hb (by decide) (by decide)),
    (mul_le_mul_of_nonneg_right hn (exp_pos _).le).trans (DP.pay hb (by decide) (by decide))⟩

include call in
theorem part_price (hg : (G.g:ℝ) ≤ exp ((b^3)^25)) (hm : exp (-(b^6)) ≤ A.μ)
    (hd : DualBounds A (b^14)) :
    Within A (b^1000) (exp (b^850)) (exp (-(b^170))) (fun x => (S.part h G x:ℂ)) := by
  have hl := A.big.trans J.room
  have ha : 1 ≤ b := by linarith only [hl]
  have hb : b ≤ b^14 := le_self_pow₀ ha (by decide)
  have hp := pos J R G
  let : NeZero (modulusOf J R G) := ⟨hp.ne'⟩
  have ht := Within.count (fun e => zero_price call e hp (DP.enlarge J.fits hb)
    (J.room.trans hb) hd (S.smooth_screen h call G e hg hm))
  have hc := count_cost hl (tag_count call G hg)
  simp_rw [S.branch_sum h] at ht
  exact ht.raise (by rw [← pow_mul];exact pow_le_pow_right₀ ha (by decide)) hc.1 hc.2

end Smooth
end Segment
end DN
end FourTerm
