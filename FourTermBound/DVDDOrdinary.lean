module

public import FourTermBound.DVDDMixed

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DI.Sample
open scoped ComplexConjugate
namespace DD
variable {N U q D : ℕ} {θ L b c r s t : ℝ}
  {f : Pt 1 → ℤ → ℝ}

lemma square_gap (hL : 10 ≤ L) :
    exp (-(3*L)) + exp (-(3*L)) < exp (-L)^2 := by
  rw [← mul_two,sq,← exp_add]
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_left
    (by linarith only [hL,add_one_le_exp L] : 2 < exp L) (exp_pos _))
  rw [← exp_add,exp_le_exp]
  linarith

lemma Mixed.close (h : Mixed f θ) (hp : 0 < N) (hL : 10 ≤ L) (a b : ℤ)
    (he : exp (-(3*L)) ≤ along hp f b a) :
    ∃ z : ℤ, |(b:ℝ)*θ+(-(a:ℝ)*θ)-z| ≤ tolerance L N := by
  refine ⟨nearest (((b:ℝ)-a)*θ),?_⟩
  rw [show (b:ℝ)*θ+(-(a:ℝ)*θ) = ((b:ℝ)-a)*θ by ring]
  have hh := (mul_le_mul_of_nonneg_right he (abs_nonneg _)).trans (h.bound hp b a)
  rw [exp_neg,inv_mul_le_iff₀ (exp_pos _),← mul_div_assoc,mul_one] at hh
  exact hh.trans (div_le_div_of_nonneg_right (exp_monotone (by linarith only [hL] :
    3*L ≤ 6*L)) (Nat.cast_nonneg _))

theorem Mixed.entry (h : Mixed f θ) (hp : 0 < N) (hL : 10 ≤ L)
    (hn : 20*L ≤ log N) (hu : N ≤ U)
    (he : exp (-L) ≤ ‖block hp U f‖) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ exp (7*L) ∧
      ∃ z : ℤ, (U:ℝ)*N*|θ-z/q| ≤ exp (20*L) := by
  have hs : (band U).Nonempty := ⟨0,by simp [band]⟩
  have hh := (square_gap hL).trans_le ((pow_le_pow_left₀ (exp_pos _).le he 2).trans
    (average_along hp U f))
  obtain ⟨a,_,ha⟩ := avg.select hh hs
  have hm := many_values hs (exp_pos _).le (fun b _ => along_bound hp f b a) ha
  refine dense (θ:=θ) (c:= -(a:ℝ)*θ) hL hp hn hu Nat.one_pos
    (by rw [Nat.cast_one]; exact one_le_exp (by linarith only [hL]))
    (filter_subset _ _) hm ?_
  simp only [Nat.cast_one,one_mul]
  exact fun b hb => h.close hp hL a b (mem_filter.mp hb).2

end DD
end FourTerm
