module

public import FourTermBound.DVDRCross
public import FourTermBound.DVDRView
public import FourTermBound.DVDRExceptional

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Local MeasureTheory Filter CX
namespace DR
variable {a m : ℕ} {i : Fin a} {x y r d L : ℝ}

open DT

namespace View
variable (V : View a m) {g : Vec m → ℝ} {p q t : Vec a}

lemma value_close (h : V.A.Good d) (hl : UnitLip g L) (hL : 0 ≤ L)
    (hpq : ∀ i, |p i-q i| ≤ r) (hr : 0 ≤ r) (ht : UnitBox t)
    (hw : t ∉ V.A.bands p (d*r) ∪ V.A.bands q (d*r)) :
    |V.value g p t - V.value g q t| ≤ L*(d*r) := by
  have hd := zero_le_one.trans h.large
  by_cases hs : UnitBox (V.A.solve p t)
  · have hs' : UnitBox (V.A.solve q t) := by
      by_contra hn
      exact hw (.inl (V.A.leave h hpq hs hn))
    rw [value,value,ite_eq_left hs,ite_eq_left hs']
    exact hl _ _ (V.inside _ _ hs ht) (V.inside _ _ hs' ht) _ (mul_nonneg hd hr)
      (V.close _ _ _ _ (mul_nonneg hd hr) (V.A.solve_move h t hpq))
  have hs' : ¬ UnitBox (V.A.solve q t) :=
    fun hq => hw (.inr (V.A.leave h (fun i => by rw [abs_sub_comm]; exact hpq i) hq hs))
  rw [value,value,ite_eq_right hs,ite_eq_right hs',sub_zero,abs_zero]
  positivity

theorem read_lip (h : V.A.Good d) (hg : Measurable g) (hb : ∀ z, |g z| ≤ 1)
    (hl : UnitLip g L) (hL : 0 ≤ L) (hr : 0 ≤ r) (hpq : ∀ i, |p i-q i| ≤ r) :
    |V.read g p - V.read g q| ≤ d^(a+1) * ((L+16*a)*r) := by
  have hd := zero_le_one.trans h.large
  have hw := (V.A.bands_meas p (d*r)).union (V.A.bands_meas q (d*r))
  have he := off_small (V.value_int hg hb p) (V.value_int hg hb q) hw
    (by positivity : 0 ≤ L*(d*r)) (fun z => (abs_sub _ _).trans
      ((add_le_add (V.value_cap hb p z) (V.value_cap hb q z)).trans (by norm_num)))
    (ae_box.mono fun _ ht => V.value_close h hl hL hpq hr ht)
  have hm := (measureReal_union_le _ _ (μ:=cubeLaw a)).trans
    (add_le_add (V.A.bands_mass p (mul_nonneg hd hr)) (V.A.bands_mass q (mul_nonneg hd hr)))
  rw [read,read,← mul_sub,abs_mul,abs_of_nonneg V.A.jac_nonneg]
  apply (mul_le_mul (V.A.jac_le h) he (abs_nonneg _) (by positivity)).trans
  rw [pow_succ]
  apply le_trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 2)))
      (by positivity : 0 ≤ d^a))
  exact le_of_eq (by ring)

end View
end DR
end FourTerm
