module

public import FourTermBound.DVQuadraticSampling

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

namespace QuadSeries
variable {T : QuadSeries n} {E : DJ.Expansion F (b^2)} {g : Orbit J.n d k} {u : Pt k}

lemma Tracks.bad (h : T.Tracks J R w F E r) (δ : ℝ) :
    R.prob (fun P => ¬ T.Covers J w F E P (exp (-δ))) ≤ exp (-r+δ) := by
  obtain ⟨e,he,hb⟩ := h
  rw [show -r+δ = -r- -δ by ring,exp_sub,le_div_iff₀ (exp_pos _),mul_comm,
    Rule.prob,← R.mul]
  apply le_trans _ hb
  apply R.mono
  intro P hP
  split
  next hn =>
    rw [mul_one]
    exact le_of_not_ge (fun h' => hn (fun g u hu => ((he P hP).2 g u hu).trans h'))
  rw [mul_zero]
  exact (he P hP).1

lemma expand (T : QuadSeries n) (P : DI.Sample.Path n J.n) (a : Pt J.n → ℂ) :
    probeAverage J T.approx P a = ∑ H ∈ T.terms, T.coeff H * probeAverage J H.value P a := by
  simp only [probeAverage,cavg,approx,sum_mul]
  rw [sum_comm,div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro H _
  rw [div_eq_mul_inv,← mul_assoc,mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => mul_assoc _ _ _

theorem Covers.extract (h : T.Covers J w F E P ε) (hs : T.Small L) (hu : u ∈ E.rows)
    (hp : 0 ≤ η)
    (hh : ε + exp L * η < ‖probeAverage J (realInput w) P (DJ.modeValue g u (E.T u))‖) :
    ∃ H ∈ T.terms, η ≤ ‖probeAverage J H.value P (DJ.modeValue g u (E.T u))‖ := by
  let a := DJ.modeValue g u (E.T u)
  by_contra! hn
  have he : ‖probeAverage J T.approx P a‖ ≤ exp L * η := by
    rw [expand]
    apply (norm_sum_le _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right hs.mass hp)
    rw [sum_mul]
    apply sum_le_sum
    intro H hH
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hn H hH).le (norm_nonneg _)
  apply hh.not_ge
  have ht : probeAverage J (realInput w) P a =
      probeAverage J (realInput w-T.approx) P a + probeAverage J T.approx P a := by
    simp only [probeAverage,Pi.sub_apply,sub_mul,cavg.sub,sub_add_cancel]
  rw [ht]
  exact (norm_add_le _ _).trans (add_le_add (h g u hu) he)

end QuadSeries

end DG
end FourTerm
