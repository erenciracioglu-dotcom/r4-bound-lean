module

public import FourTermBound.DVDFResidual

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing DI.Sample
namespace DF.Paths
variable {I J : Box} {n m N D q : ℕ} {a b c u ε r : ℝ}
  {L : Finset (Pt n)} {f g : Pt n → ℝ} {x y : Pt n}
  {T : Finset (Pt m)} {z w : Pt m} {V W : Slopes n m}
  {R H : Finset (Slopes n m)} {U : Fin n → ℕ}

open DG
variable {S : Progressions J.n} {A : Axes J.n} {U₀ : Fin I.n → ℕ}

variable {t t' : Pt J.n} {X Y : Pt I.n} {E : Pt I.n → ℝ}


lemma weighted_bound {α : Type} (Q : Rule α) (Z W : α → ℝ)
    (hw : ∀ x, 0 ≤ W x ∧ W x ≤ 1) (ha : 0 < a)
    (he : Q.apply (fun x => (Z x)^2) ≤ a^2) :
    |Q.apply (fun x => W x*Z x)| ≤ a := by
  have h₁ : Q.apply (fun x => 2*a*(W x*Z x)-(Z x)^2) ≤ a^2 := by
    apply Q.cap (sq_nonneg _)
    intro x _
    have ht := mul_self_le_mul_self (hw x).1 (hw x).2
    linarith only [sq_nonneg (a*W x-Z x),mul_le_mul_of_nonneg_left ht (sq_nonneg a)]
  have h₂ : Q.apply (fun x => -2*a*(W x*Z x)-(Z x)^2) ≤ a^2 := by
    apply Q.cap (sq_nonneg _)
    intro x _
    have ht := mul_self_le_mul_self (hw x).1 (hw x).2
    linarith only [sq_nonneg (a*W x+Z x),mul_le_mul_of_nonneg_left ht (sq_nonneg a)]
  rw [Rule.sub,Rule.mul] at h₁ h₂
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ ha <;> linarith only [he,h₁,h₂]

theorem Residual.weighted {tag : Pt I.n → Pt I.n}
    (h : Residual I b tag E) (hs : Settings I J N U₀ S b) (hb : 100 ≤ b)
    (W : DI.Sample.Path I.n J.n → ℝ) (hw : ∀ P, 0 ≤ W P ∧ W P ≤ 1) :
    |(rule I J.n U₀).apply (fun P => W P*sampled E S.support P)| ≤ exp (-(20*b)) := by
  apply weighted_bound _ _ _ hw (exp_pos _)
  rw [sq,← exp_add,show -(20*b) + -(20*b) = -(40*b) by ring]
  exact h.second hs hb

end DF.Paths
end FourTerm
