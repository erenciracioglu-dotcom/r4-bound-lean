module

public import FourTermBound.DVHuberTail
public import FourTermBound.DVDGIterations

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DI.Sample
namespace DG
variable {I J : Box} {n m d k D N : ℕ} {b L r ε δ η : ℝ} {U : Fin I.n → ℕ}
  {P : DI.Sample.Path n J.n} {w : Pt n → ℝ} {F : Test d k}
  {a : Pt J.n → ℂ} {R : Rule (DI.Sample.Path n J.n)}


variable {W H : Padded I → ℝ} {Q : QuadSeries I.n}
attribute [local irreducible] npowRec

open Huber
def readTerm (I : Box) (T : Term I.n) (x : Padded I) := T.eval (unpad I x)

lemma read_cap (I : Box) (T : Term I.n) (x : Padded I) :
    |readTerm I T x| ≤ 1 := by
  have hh := T.F.cap (T.g.X (unpad I x)) (T.g.Z (unpad I x))
  exact (abs_of_nonneg hh.1).trans_le hh.2

lemma read_trained (Y : Finset (Term I.n)) (w : Term I.n → ℝ) (x : Padded I) :
    (trained Y w).approx (unpad I x) = (expand Y w (readTerm I) x:ℂ) := by
  rw [expand,Complex.ofReal_sum]
  simp only [QuadSeries.approx,trained,Complex.ofReal_mul]
  rfl

lemma finish {Y : Finset (Term I.n)} {w : Term I.n → ℝ} (hb : 100 ≤ b)
    (hy : Y.card ≤ iterations b)
    (hw : ∀ i ∈ Y, Data i.F (b^280) ∧ |w i| ≤ (iterations b:ℝ))
    (hh : (pairing I).cube (onGroup (Huber.normalized (exp (b^18))
      (Huber.residual W Y w (readTerm I)))) ≤ exp (-(b^40)))
    (hp : energy univ (exp (b^18)) (Huber.residual W Y w (readTerm I)) ≤ 1) :
    ∃ Q H E, Approx I b W Q H E := by
  let f := Huber.residual W Y w (readTerm I)
  let R := exp (b^18)
  have hr : 1 ≤ R := one_le_exp (by positivity)
  have hr' : 0 < R := exp_pos _
  refine ⟨trained Y w,Huber.normalized R f,fun x => ((f x-R*Huber.normalized R f x:ℝ):ℂ),
    trained_small hb hy hw,valid hr f,hh,?_,?_⟩
  · simp only [Complex.norm_real,Real.norm_eq_abs]
    apply (mean_tail hr' hp).trans
    rw [one_div,show R = exp (b^18) from rfl,← exp_neg]
    exact exp_monotone (neg_le_neg (pow_le_pow_right₀ (by linarith only [hb]) (by decide)))
  intro x
  rw [read_trained,onGroup,Complex.ofReal_sub,Complex.ofReal_mul]
  change (W x:ℂ) - _ = (R:ℂ) * _ + _
  rw [show f x = W x - expand Y w (readTerm I) x from rfl,Complex.ofReal_sub]
  ring

theorem Inverse.ambient (h : Inverse D) : Ambient D := by
  intro I b hb hd hn hm hl W hw
  have hr : 1 ≤ exp (b^18) := one_le_exp (by positivity)
  have he := initial univ_nonempty (exp_pos (b^18)).le (fun i _ => hw i)
  obtain ⟨Y,w,hy,hu,ho,hf⟩ := learn univ univ_nonempty (readTerm I)
    (fun i => Data i.F (b^280))
    (fun W => (pairing I).cube (onGroup W) ≤ exp (-(b^40)))
    hr (exp_pos (-(b^280))).le (exp_le_one_iff.mpr (by simp only [neg_nonpos]; positivity))
    (fun i _ x _ => read_cap I i x)
    (fun g hg h₀ => h I b hb hd hn hm hl g hg (lt_of_not_ge h₀))
    (he.trans_lt (enough_steps hb))
  exact finish hb hy hu ho (hf.trans he)

end DG
end FourTerm
