module

public import FourTermBound.DVXSliceBox

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
open scoped ComplexConjugate
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DX
open DG Cubes Cubes.Count

variable {m : ℕ}

lemma quads_nonempty {S : Finset (Pt m)} (hS : S.Nonempty) : (quads S).Nonempty := by
  obtain ⟨v,hv⟩ := hS
  refine ⟨(v,v,v),mem_quads.mpr ⟨⟨hv,hv,hv⟩,?_⟩⟩
  show v + v - v ∈ S
  rw [add_sub_cancel_right]
  exact hv

lemma quads_card_le (S : Finset (Pt m)) : (quads S).card ≤ S.card^3 := by
  unfold quads
  refine (card_filter_le _ _).trans_eq ?_
  rw [card_product,card_product]
  ring

lemma fourth_average {a c q s Q : ℝ} (hs : 0 < s) (hQ : 0 < Q) (hQs : Q ≤ s^3) (hc : 0 < c)
    (ha : 0 ≤ a) (h : a ≤ c * s * q) : a / s^4 ≤ c * (q / Q) := by
  have hq : 0 ≤ q := by
    refine le_of_mul_le_mul_left ?_ (mul_pos hc hs)
    rw [mul_zero]
    exact ha.trans h
  rw [div_le_iff₀ (pow_pos hs 4)]
  refine h.trans ?_
  have h1 : q ≤ q / Q * s^3 := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hQ]
    exact mul_le_mul_of_nonneg_left hQs hq
  calc c * s * q ≤ c * s * (q / Q * s^3) := mul_le_mul_of_nonneg_left h1 (mul_pos hc hs).le
    _ = c * (q / Q) * s^4 := by ring

/-- On a product of progressions in `m` variables, the fourth power of the
mean of a real function against an exponential phase is at most `4^m` times
the parallelogram average of the function. -/
theorem slice_fourth (V : Progressions m) (F : Pt m → ℝ) {χ : Pt m → ℂ} (hχ : Phase m χ) :
    ‖cavg V.support (fun v => (F v : ℂ) * χ v)‖^4 ≤ (4:ℝ)^m *
      avg (quads V.support) (fun t => F t.1 * F t.2.1 * F t.2.2 * F (t.2.1 + t.2.2 - t.1)) := by
  have hS : (0:ℝ) < V.support.card := by exact_mod_cast card_pos.mpr V.present
  have hQ : (0:ℝ) < (quads V.support).card := by
    exact_mod_cast card_pos.mpr (quads_nonempty V.present)
  have hQS : ((quads V.support).card : ℝ) ≤ (V.support.card : ℝ)^3 := by
    exact_mod_cast quads_card_le V.support
  have hn : ‖cavg V.support (fun v => (F v : ℂ) * χ v)‖^4 =
      ‖∑ v ∈ V.support, (F v : ℂ) * χ v‖^4 / (V.support.card : ℝ)^4 := by
    rw [cavg,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hS,div_pow]
  rw [hn,avg]
  exact fourth_average hS hQ hQS (by positivity) (pow_nonneg (norm_nonneg _) 4)
    (slice_fourth_sum V F hχ)

/-- The same bound with the 2-cube average of the function on the right. -/
theorem slice_cube_fourth (V : Progressions m) (F : Pt m → ℝ) {χ : Pt m → ℂ}
    (hχ : Phase m χ) :
    ‖cavg V.support (fun v => (F v : ℂ) * χ v)‖^4 ≤ (4:ℝ)^m *
      ‖cavg (cubes 2 V) (fun X => ∏ s : Face 2, (F (point (rows X) s) : ℂ))‖ := by
  refine (slice_fourth V F hχ).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have he : cavg (cubes 2 V) (fun X => ∏ s : Face 2, (F (point (rows X) s) : ℂ)) =
      ((avg (quads V.support) (fun t =>
        F t.1 * F t.2.1 * F t.2.2 * F (t.2.1 + t.2.2 - t.1)) : ℝ) : ℂ) := by
    rw [← cavg.cast]
    refine (square_avg V (fun _ x => (F x : ℂ))).trans (cavg.congr fun t _ => ?_)
    simp only [Complex.ofReal_mul]
  rw [he,Complex.norm_real,Real.norm_eq_abs]
  exact le_abs_self _

end DX
end FourTerm
