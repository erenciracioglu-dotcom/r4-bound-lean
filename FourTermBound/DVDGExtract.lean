module

public import FourTermBound.DVDGLinear

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DI.Sample
namespace DG
variable {I J : Box} {n m D N : ℕ} {b L r ε δ η : ℝ} {U : Fin I.n → ℕ}
  {V : Progressions m} {P : DI.Sample.Path n m} {f : Pt n → ℂ} {a : Pt m → ℝ}

namespace Series
variable {T : Series n} {R : Rule (DI.Sample.Path n m)}

lemma Small.size (h : T.Small L) : (T.freq.card:ℝ) ≤ exp L :=
  (le_add_of_nonneg_right (sum_nonneg (fun _ _ => norm_nonneg _))).trans h

lemma Small.mass (h : T.Small L) : ∑ ξ ∈ T.freq, ‖T.coef ξ‖ ≤ exp L :=
  (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans h

lemma Tracks.bad (h : T.Tracks R V f r) (ε : ℝ) :
    R.prob (fun P => ¬ T.Covers V f P (exp (-ε))) ≤ exp (-r+ε) := by
  obtain ⟨e,he,hb⟩ := h
  rw [show -r+ε = -r- -ε by ring,exp_sub,le_div_iff₀ (exp_pos _),mul_comm,
    Rule.prob,← R.mul]
  apply le_trans _ hb
  apply R.mono
  intro P hP
  split
  next hn =>
    rw [mul_one]
    exact le_of_not_ge (fun h' => hn (fun a ha => (he P hP a ha).trans h'))
  rw [mul_zero]
  exact (norm_nonneg _).trans (he P hP _ (Affine.const 0))

lemma expansion (T : Series n) (V : Progressions m) (P : DI.Sample.Path n m)
    (a : Pt m → ℝ) :
    probe V T.approx P a =
      ∑ ξ ∈ T.freq, T.coef ξ * cavg V.support
        (fun y => wave (a y + form 0 ξ (site P y))) := by
  simp only [probe,cavg,approx,sum_mul]
  rw [sum_comm,div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro ξ _
  rw [div_eq_mul_inv,← mul_assoc,mul_sum]
  congr 1
  apply sum_congr rfl
  intro y _
  rw [wave.add,mul_comm (wave (a y)),mul_assoc]

theorem Covers.extract (h : T.Covers V f P ε) (hs : T.Small L) (ha : Affine a)
    (hp : 0 ≤ η) (hh : ε + exp L * η < ‖probe V f P a‖) :
    ∃ ξ ∈ T.freq, η ≤ ‖cavg V.support (fun y => wave (a y + form 0 ξ (site P y)))‖ := by
  by_contra! hn
  have he : ‖probe V T.approx P a‖ ≤ exp L * η := by
    rw [expansion]
    apply (norm_sum_le _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right hs.mass hp)
    rw [sum_mul]
    apply sum_le_sum
    intro ξ hξ
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hn ξ hξ).le (norm_nonneg _)
  apply hh.not_ge
  have ht : probe V f P a = probe V (f-T.approx) P a + probe V T.approx P a := by
    simp only [probe,Pi.sub_apply,sub_mul,cavg.sub,sub_add_cancel]
  rw [ht]
  exact (norm_add_le _ _).trans (add_le_add (h a ha) he)

end Series

end DG
end FourTerm
