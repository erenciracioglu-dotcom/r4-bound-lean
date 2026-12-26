module

public import FourTermBound.DVCXLinePoly

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid MeasureTheory
namespace CX
variable {m n : ℕ} {C u : ℝ} {i : Fin m} {f g : Vec m → ℝ}

theorem LinePoly.ratio {k : ℕ} (hf : LinePoly f n) (hg : LinePoly g k)
    (hn : ∀ x, g x ≠ 0) : AlongControl (fun x => f x / g x) (n+k) := by
  intro i x
  obtain ⟨p,hp,he⟩ := hf.2 i x
  obtain ⟨q,hq,he'⟩ := hg.2 i x
  refine ⟨Polynomial.derivative p * q - p * Polynomial.derivative q,?_,?_⟩
  · have dp := Polynomial.natDegree_derivative_le p
    have dq := Polynomial.natDegree_derivative_le q
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le
      (Polynomial.natDegree_mul_le.trans (by omega))
      (Polynomial.natDegree_mul_le.trans (by omega)))
  intro t
  have hqn : q.eval t ≠ 0 := (he' t) ▸ hn _
  have h := part_line (hf.1.div hg.1 hn) i x t
  simp only [Pi.div_apply,he,he'] at h
  have hd := h.unique ((p.hasDerivAt t).div (q.hasDerivAt t) hqn)
  dsimp only
  change partD i (f / g) _ = 0 ↔ _
  rw [hd,div_eq_zero_iff,or_iff_left (pow_ne_zero 2 hqn)]
  simp only [Polynomial.eval_sub,Polynomial.eval_mul]

def Ratio (f : Vec m → ℝ) (n : ℕ) :=
  ∃ p q : Vec m → ℝ, LinePoly p n ∧ LinePoly q n ∧ (∀ x, q x ≠ 0) ∧ (∀ x, f x = p x/q x)

theorem Ratio.smooth (h : Ratio f n) : ContDiff ℝ 1 f := by
  obtain ⟨p,q,hp,hq,hz,he⟩ := h
  rw [funext he]
  exact hp.1.div hq.1 hz

theorem Ratio.control (h : Ratio f n) : AlongControl f (n+n) := by
  obtain ⟨p,q,hp,hq,hz,he⟩ := h
  rw [funext he]
  exact hp.ratio hq hz

end CX
end FourTerm
