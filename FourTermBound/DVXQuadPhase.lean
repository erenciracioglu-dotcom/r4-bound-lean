module

public import FourTermBound.DVXSliceEighth
public import FourTermBound.DVReindex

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

/-- An affine function has zero alternating sum over a parallelogram. -/
lemma affine_quad {g : Pt m → ℝ} (hg : ∃ β α, g = form β α) (a b c : Pt m) :
    g a - g b - g c + g (b + c - a) = 0 := by
  obtain ⟨β,α,rfl⟩ := hg
  have key : ∑ j, α j * (((b + c - a) j : ℤ) : ℝ) =
      (∑ j, α j * (b j : ℝ)) + (∑ j, α j * (c j : ℝ)) - ∑ j, α j * (a j : ℝ) := by
    rw [← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [Pi.add_apply,Pi.sub_apply,Int.cast_add,Int.cast_sub]
    ring
  simp only [form]
  rw [key]
  ring

/-- A quadratic function has zero alternating sum over the eight corners of
a 3-cube. -/
lemma quadratic_oct {Q : Pt m → ℝ} (hQ : Quadratic Q) (q : (Pt m × Pt m × Pt m) × Pt m) :
    Q q.1.1 - Q q.1.2.1 - Q q.1.2.2 + Q (q.1.2.1 + q.1.2.2 - q.1.1) - Q q.2 +
      Q (q.2 + (q.1.2.1 - q.1.1)) + Q (q.2 + (q.1.2.2 - q.1.1)) -
      Q (q.2 + (q.1.2.1 + q.1.2.2 - q.1.1 - q.1.1)) = 0 := by
  obtain ⟨⟨a,b,c⟩,e⟩ := q
  have h := affine_quad (hQ.derivative (e - a)) a b c
  have e1 : a + (e - a) = e := by abel
  have e2 : b + (e - a) = e + (b - a) := by abel
  have e3 : c + (e - a) = e + (c - a) := by abel
  have e4 : b + c - a + (e - a) = e + (b + c - a - a) := by abel
  simp only [e1,e2,e3,e4] at h
  show Q a - Q b - Q c + Q (b + c - a) - Q e + Q (e + (b - a)) + Q (e + (c - a)) -
    Q (e + (b + c - a - a)) = 0
  linarith only [h]

lemma wave_oct (x0 x1 x2 x3 x4 x5 x6 x7 : ℝ)
    (h : x0 - x1 - x2 + x3 - x4 + x5 + x6 - x7 = 0) :
    wave x0 * conj (wave x1) * conj (wave x2) * wave x3 *
      (conj (wave x4) * (wave x5 * wave x6 * conj (wave x7))) = 1 := by
  have e : wave x0 * conj (wave x1) * conj (wave x2) * wave x3 *
      (conj (wave x4) * (wave x5 * wave x6 * conj (wave x7))) =
      wave (x0 + -x1 + -x2 + x3 + (-x4 + (x5 + x6 + -x7))) := by
    simp only [wave.add,wave.neg]
  have h0 : x0 + -x1 + -x2 + x3 + (-x4 + (x5 + x6 + -x7)) = 0 := by linarith only [h]
  rw [e,h0]
  exact wave_zero

/-- The product of a real function over the eight corners of a 3-cube. -/
def octReal (F : Pt m → ℝ) (q : (Pt m × Pt m × Pt m) × Pt m) : ℝ :=
  F q.1.1 * F q.1.2.1 * F q.1.2.2 * F (q.1.2.1 + q.1.2.2 - q.1.1) *
    (F q.2 * (F (q.2 + (q.1.2.1 - q.1.1)) * F (q.2 + (q.1.2.2 - q.1.1)) *
      F (q.2 + (q.1.2.1 + q.1.2.2 - q.1.1 - q.1.1))))

/-- For a real function twisted by a quadratic phase the phase drops out of
the product over the corners of a 3-cube. -/
lemma phase_oct_term (F : Pt m → ℝ) {Q : Pt m → ℝ} (hQ : Quadratic Q)
    (q : (Pt m × Pt m × Pt m) × Pt m) :
    octTerm (fun v => (F v : ℂ) * wave (Q v)) q = ((octReal F q : ℝ) : ℂ) := by
  have hw := wave_oct _ _ _ _ _ _ _ _ (quadratic_oct hQ q)
  unfold octTerm octReal
  simp only [map_mul,Complex.conj_ofReal,Complex.ofReal_mul]
  linear_combination ((F q.1.1 : ℂ) * (F q.1.2.1 : ℂ) * (F q.1.2.2 : ℂ) *
    (F (q.1.2.1 + q.1.2.2 - q.1.1) : ℂ) * ((F q.2 : ℂ) *
      ((F (q.2 + (q.1.2.1 - q.1.1)) : ℂ) * (F (q.2 + (q.1.2.2 - q.1.1)) : ℂ) *
        (F (q.2 + (q.1.2.1 + q.1.2.2 - q.1.1 - q.1.1)) : ℂ)))) * hw

lemma octs_nonempty {S : Finset (Pt m)} (hS : S.Nonempty) : (octs S).Nonempty := by
  obtain ⟨v,hv⟩ := hS
  have e1 : v + v - v = v := add_sub_cancel_right v v
  have e2 : v + (v - v) = v := by rw [sub_self,add_zero]
  have e3 : v + (v + v - v - v) = v := by rw [e1,sub_self,add_zero]
  refine ⟨((v,v,v),v),mem_octs.mpr ⟨⟨mem_quads.mpr ⟨⟨hv,hv,hv⟩,?_⟩,hv⟩,?_,?_,?_⟩⟩
  · show v + v - v ∈ S
    rw [e1]
    exact hv
  · show v + (v - v) ∈ S
    rw [e2]
    exact hv
  · show v + (v - v) ∈ S
    rw [e2]
    exact hv
  · show v + (v + v - v - v) ∈ S
    rw [e3]
    exact hv

lemma octs_card_le (S : Finset (Pt m)) : (octs S).card ≤ S.card^4 := by
  unfold octs
  refine (card_filter_le _ _).trans ?_
  rw [card_product]
  calc (quads S).card * S.card ≤ S.card^3 * S.card :=
        Nat.mul_le_mul_right _ (quads_card_le S)
    _ = S.card^4 := by ring

lemma eighth_average {a c q s Q : ℝ} (hs : 0 < s) (hQ : 0 < Q) (hQs : Q ≤ s^4) (hc : 0 < c)
    (ha : 0 ≤ a) (h : a ≤ (c * s)^4 * q) : a / s^8 ≤ c^4 * (q / Q) := by
  have hcs : 0 < (c * s)^4 := pow_pos (mul_pos hc hs) 4
  have hq : 0 ≤ q := by
    refine le_of_mul_le_mul_left ?_ hcs
    rw [mul_zero]
    exact ha.trans h
  rw [div_le_iff₀ (pow_pos hs 8)]
  refine h.trans ?_
  have h1 : q ≤ q / Q * s^4 := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hQ]
    exact mul_le_mul_of_nonneg_left hQs hq
  calc (c * s)^4 * q ≤ (c * s)^4 * (q / Q * s^4) := mul_le_mul_of_nonneg_left h1 hcs.le
    _ = c^4 * (q / Q) * s^8 := by ring

/-- The 3-cube average of a real function on a product of progressions. -/
def octMean (V : Progressions m) (F : Pt m → ℝ) : ℝ := avg (octs V.support) (octReal F)

/-- On a product of progressions in `m` variables, the eighth power of the
mean of a real function against a quadratic phase is at most `(4^m)^4` times
the 3-cube average of the function. -/
theorem slice_eighth (V : Progressions m) (F : Pt m → ℝ) {Q : Pt m → ℝ} (hQ : Quadratic Q) :
    ‖cavg V.support (fun v => (F v : ℂ) * wave (Q v))‖^8 ≤ ((4:ℝ)^m)^4 * octMean V F := by
  have hS : (0:ℝ) < V.support.card := by exact_mod_cast card_pos.mpr V.present
  have hO : (0:ℝ) < (octs V.support).card := by
    exact_mod_cast card_pos.mpr (octs_nonempty V.present)
  have hOS : ((octs V.support).card : ℝ) ≤ (V.support.card : ℝ)^4 := by
    exact_mod_cast octs_card_le V.support
  have hsum := slice_eighth_gen V (fun v => (F v : ℂ) * wave (Q v))
  have hre : (∑ q ∈ octs V.support, octTerm (fun v => (F v : ℂ) * wave (Q v)) q).re =
      ∑ q ∈ octs V.support, octReal F q := by
    rw [sum_congr rfl (fun q _ => phase_oct_term F hQ q),← Complex.ofReal_sum,
      Complex.ofReal_re]
  rw [hre] at hsum
  have hn : ‖cavg V.support (fun v => (F v : ℂ) * wave (Q v))‖^8 =
      ‖∑ v ∈ V.support, (F v : ℂ) * wave (Q v)‖^8 / (V.support.card : ℝ)^8 := by
    rw [cavg,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hS,div_pow]
  rw [hn,octMean,avg]
  exact eighth_average hS hO hOS (by positivity) (pow_nonneg (norm_nonneg _) 8) hsum

end DX
end FourTerm
