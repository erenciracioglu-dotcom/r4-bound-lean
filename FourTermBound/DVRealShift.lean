module

public import FourTermBound.DVFactors

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


open Grid Smoothing
namespace DT
variable {p d a k d₀ : ℕ} {w : ℝ} {I : Box} {U : Fiber I d}

def composeReal (A : Fin k → Vec a) (E : Fin a → Vec d) (v : ℝ) : Fin k → Vec d :=
  fun r i => (∑ l, A r l * E l i)/v

lemma real_split (A : Fin k → Vec a) (E : Fin a → Vec d) (v : ℝ) (b : Vec d) (z : Vec a) :
    mat A (mat E (Local.arg b v) - z) =
      (mat (composeReal A E v) b - mat A z) - action (composeReal A E v) (integers b) := by
  rw [mat_sub,mat_pull,sub_right_comm]
  congr 1
  ext r
  simp only [mat,Pi.sub_apply,action,integers,composeReal,Local.arg,residual,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  ring

lemma add_adjustments (A : Fin k → Vec a) (E : Fin a → Vec d) (v : ℝ) (b : Vec d)
    (z : Vec a) (M : Fin k → Vec a) (H : Fin a → Pt d) (y : Pt a) :
    mat A (mat E (Local.arg b v) - z) + action M (linear H (integers b)-y) =
      (mat (composeReal A E v) b - mat A z - action M y) +
        action (fun r i => -(matrix (composeReal A E v) M H r i)) (integers b) := by
  have he (D : Fin k → Vec d) (t : Pt d) :
      action (fun r i => -(D r i)) t = -action D t := by
    ext r
    simp only [action,Pi.neg_apply,neg_mul,sum_neg_distrib]
  rw [real_split,action_sub,he,mat_action]
  abel

namespace Setup
variable (S : Setup p w U d₀ k)

lemma chart_degree (l : Fin d) : Quadratic fun i => S.chart i l :=
  ⟨chartPolys U (idCut I) S.b l,fun _ => rfl⟩

def correction (A : Fin k → Vec a) (E : Fin a → Vec d) (z : Vec a) (M : Fin k → Vec a)
    (Q : Pt I.n → Pt S.n → Pt a) (i : Pt I.n) (u : Pt S.n) :=
  mat (composeReal A E (chartWidth (B p) w)) (S.chart i) - mat A z - action M (Q i u)

lemma correction_degree (A : Fin k → Vec a) (E : Fin a → Vec d) (z : Vec a)
    (M : Fin k → Vec a) {Q : Pt I.n → Pt S.n → Pt a}
    (h : ∀ l, Mixed fun i u => (Q i u l:ℝ)) (r : Fin k) :
    Mixed fun i u => S.correction A E z M Q i u r := by
  have h₁ := mat_quad (composeReal A E (chartWidth (B p) w)) S.chart_degree r
  have h₂ := mat_mixed M (x:=fun i u => asReal (Q i u)) h r
  simp only [correction,Pi.sub_apply,sub_eq_add_neg,Pi.add_apply,Pi.neg_apply]
  have h₃ := h₁.add (Quadratic.const (-(mat A z r)))
  simpa only [mat_int,neg_one_mul] using (Mixed.left h₃).add (h₂.scale (-1))

end Setup
end DT
end FourTerm
