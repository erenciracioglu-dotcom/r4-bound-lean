module

public import FourTermBound.DVSeriesBundle

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Cubes
namespace Series
open DM Cubes.Count
variable {j n l m q L : ℕ} {a b t N S R : ℝ}
variable {ν : Pos j → ℝ} {s t' : Finset (Col j)} {f g : Col j → ℂ}
variable {A D : ℝ} {M : ℕ}

variable {ι : Type} [Fintype ι]

namespace Bundle
variable {P : Bundle ι j} {z x : Words ι j}

structure Priced (P : Bundle ι j) (b : ℝ) : Prop where
  low : 100 ≤ b
  dim : (Fintype.card ι:ℝ) ≤ b
  order : j ≤ 3
  data : P.Sound (b^6) (b^30)

namespace Priced
variable (p : P.Priced b)
include p

lemma price : Fintype.card ι*(10001*(b^6)^3) ≤ b^22 := by
  have hb := p.low
  have hh : 10001 ≤ b^3 := (by norm_num : (10001:ℝ) ≤ 100^3).trans
    (pow_le_pow_left₀ (by norm_num) hb _)
  apply (mul_le_mul p.dim (mul_le_mul_of_nonneg_right hh (by positivity))
    (by positivity) (by positivity)).trans
  exact le_of_eq (by ring)

lemma mass : ∑ x ∈ P.indices (b^30), ‖P.weight x‖ ≤ exp (b^22) :=
  (weight_sum p.data).trans (exp_monotone p.price)

lemma size : ((P.indices (b^30)).card:ℝ) ≤ exp (b^33) := by
  apply (count p.data).trans
  apply exp_monotone
  have hb := p.low
  have hh : 200 ≤ b^2 := (by norm_num : (200:ℝ) ≤ 100^2).trans
    (pow_le_pow_left₀ (by norm_num) hb _)
  apply (mul_le_mul p.dim (mul_le_mul_of_nonneg_right hh (by positivity))
    (by positivity) (by positivity)).trans
  exact le_of_eq (by ring)

lemma norm_bound (hz : P.Range (b^6) z) : ‖P.original z‖ ≤ exp (b^22) :=
  (cap p.data hz).trans (exp_monotone p.price)

lemma error (hz : P.Range (b^6) z) :
    ‖P.original z-P.series (b^30) z‖ ≤ exp (-(b^29)) := by
  have hb := p.low
  have hb' : 1 ≤ b := by linarith
  apply (bound p.data (by positivity) hz).trans
  apply (mul_le_mul_of_nonneg_right
    (p.dim.trans (show b ≤ exp b by linarith only [add_one_le_exp b])) (exp_pos _).le).trans
  rw [← exp_add]
  apply exp_monotone
  have hu : 100*b^29 ≤ b^30 := by rw [show b^30 = b*b^29 by ring]; gcongr
  linarith only [p.price,hu,le_self_pow₀ hb' (by decide : (29:ℕ) ≠ 0),
    pow_le_pow_right₀ hb' (by decide : 22 ≤ 29),hb']

end Priced
end Bundle
end Series
end Cubes
end FourTerm
