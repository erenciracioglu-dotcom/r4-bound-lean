module

public import FourTermBound.DVBox

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DG.Walk
variable {r t N a b d : ℝ}

lemma density_cost (hr : 0 < r) (hh : r ≤ 1/100) (hn : 0 < N)
    (ha : r*N ≤ a) : r^3*N ≤ r*a/4 ∧ r^4*N ≤ r^2*a/100 := by
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ r^2*N by positivity),
      mul_le_mul_of_nonneg_left ha hr.le,show 0 ≤ r^2*N by positivity]
  linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ r^3*N by positivity),
    mul_le_mul_of_nonneg_left ha (sq_nonneg r)]

lemma diff_cost (hr : 0 < r) (hh : r ≤ 1/100) (hn : 0 < N)
    (ha : r*N ≤ a) (hb : r*b ≤ N) (hb' : 0 ≤ b) (hd : 0 ≤ d)
    (hc : d*((r*a/4)*(r^2*a/100)^2) ≤ b^4) : r^15*d ≤ N := by
  obtain ⟨hx,hy⟩ := density_cost hr hh hn ha
  have hl := mul_le_mul_of_nonneg_left (mul_le_mul hx (pow_le_pow_left₀ (by positivity) hy 2)
    (sq_nonneg _) ((by positivity : 0 ≤ r^3*N).trans hx)) hd
  have ht := mul_le_mul_of_nonneg_left (hl.trans hc) (show 0 ≤ r^4 by positivity)
  have hv := pow_le_pow_left₀ (mul_nonneg hr.le hb') hb 4
  apply le_of_mul_le_mul_right _ (show 0 < N^3 by positivity)
  linarith only [ht,hv]

end DG.Walk
end FourTerm
