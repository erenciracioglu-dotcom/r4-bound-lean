module

public import FourTermBound.DVCZQuarter

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace CZ
open ShiftRoth
variable {a b x y M h d w q : ℝ}

local notation "av" => ShiftRoth.avg
variable {I : Type} {P : Finset I} {X Y : I → ℝ}

lemma avg_norm (P : Finset I) (X : I → ℝ) (a : ℝ) :
    av P (fun i => X i/a) = av P X/a := by
  simp only [div_eq_mul_inv,avg_mul]

lemma avg_norm_le (ha : 0 < a) (hx : av P X ≤ a) :
    av P (fun i => X i/a) ≤ 1 := by
  rw [avg_norm,div_le_one ha]
  exact hx

lemma variance (hp : P.Nonempty) (hm : av P X ≤ 1)
    (hd : 1+d ≤ av P (fun i => (X i)^2)) :
    d ≤ av P (fun i => (X i-1)^2) := by
  simp_rw [sub_sq,one_pow,mul_one,avg_add,avg_sub,mul_avg,avg_const hp]
  linarith only [hd,hm]

lemma avg_pot (hp : P.Nonempty) (hx : av P X ≤ 1) (hy : av P Y ≤ 1)
    (ht : ∀ i ∈ P, 4*pot (X i) (Y i) + h*(X i-1)^2 ≤ 2+X i+Y i)
    (hh : 0 ≤ h) (hd : 1+d ≤ av P (fun i => (X i)^2)) :
    av P (fun i => pot (X i) (Y i)) ≤ 1 - h*d/4 := by
  have he := avg_mono ht
  simp only [avg_add,mul_avg,avg_const hp] at he
  have hg := mul_le_mul_of_nonneg_left (variance hp hx hd) hh
  linarith only [he,hg,hx,hy]

lemma avg_scale (_hp : P.Nonempty) (ha : 0 < a) (hb : 0 < b)
    (hx : ∀ i ∈ P, 0 ≤ X i) (hy : ∀ i ∈ P, 0 ≤ Y i)
    (hu : av P (fun i => pot (X i/a) (Y i/b)) ≤ w) :
    av P (fun i => pot (X i) (Y i)) ≤ w * pot a b := by
  have he := avg_congr (s:=P) (fun i hi => pot_div (hx i hi) (hy i hi) a b)
  rw [he,avg_norm,div_le_iff₀ (show 0 < pot a b from mul_pos (quart_pos ha) (quart_pos hb))] at hu
  exact hu

lemma average_pot (hp : P.Nonempty) (ha : 0 < a) (hb : 0 < b)
    (hx : ∀ i ∈ P, 0 ≤ X i) (hy : ∀ i ∈ P, 0 ≤ Y i)
    (hx' : av P X ≤ a) (hy' : av P Y ≤ b) :
    av P (fun i => pot (X i) (Y i)) ≤ pot a b := by
  rw [← one_mul (pot a b)]
  apply avg_scale hp ha hb hx hy
  have he := avg_mono (s:=P) (fun i hi =>
    pot_tangent (div_nonneg (hx i hi) ha.le) (div_nonneg (hy i hi) hb.le))
  simp only [avg_add,mul_avg,avg_const hp] at he
  linarith only [he,avg_norm_le ha hx',avg_norm_le hb hy']

lemma average_strict (hp : P.Nonempty) (ha : 0 < a) (hb : 0 < b)
    (hx : ∀ i ∈ P, 0 ≤ X i) (hy : ∀ i ∈ P, 0 ≤ Y i)
    (hx' : av P X ≤ a) (hy' : av P Y ≤ b)
    (hm : 1 ≤ M) (hc : ∀ i ∈ P, X i/a ≤ M)
    (hh : h*(4*M) ≤ 1) (hh' : 0 ≤ h)
    (hd : 1+d ≤ av P (fun i => (X i/a)^2)) :
    av P (fun i => pot (X i) (Y i)) ≤ (1-h*d/4)*pot a b := by
  apply avg_scale hp ha hb hx hy
  exact avg_pot hp (avg_norm_le ha hx') (avg_norm_le hb hy')
    (fun i hi => pot_strict (div_nonneg (hx i hi) ha.le) (div_nonneg (hy i hi) hb.le)
      hm (hc i hi) hh hh') hh' hd

end CZ
end FourTerm
