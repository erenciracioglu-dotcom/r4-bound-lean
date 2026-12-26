module

public import FourTermBound.DVInputBounds

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DN
variable {p d C : ℕ} {w t c δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

variable {n a l m : ℕ} {b : ℝ}

open Matrix Cubes Cubes.Count FiberSum FiberSum.Split FiberSum.LinearMesh DM
variable {j : ℕ} {Y : ℝ}

namespace CoeffRow
variable (R : CoeffRow p n) {X X' : Table n j} {e : Moving j × Bool → Fin n}

variable {z z' : Pos j → ℝ} {r : ℝ}



/-- Exact support condition in ordinary coefficient units. -/
def Envelope (q : Mono n → ℝ) := ∀ m, |q m/R.unit 1 m - R.center m| ≤ R.half m

lemma real_envelope (hb : 100 ≤ B p) {q : Mono n → ℝ} (hz : R.realInput q ≠ 0) :
    R.Envelope q := by
  intro m
  apply le_of_not_gt
  intro h
  apply hz
  refine prod_eq_zero (mem_univ m) ?_
  rw [Stretch.adjust,realBump,Offset.bump,tent_off (R.profile hb le_rfl m).pos h.le,
    zero_div,zero_div]

lemma int_envelope (hb : 100 ≤ B p) (hy : 0 < Y) {q : Word n} (hz : R.price Y q ≠ 0) :
    R.Envelope (fun m => (q m:ℝ)/Y) := by
  intro m
  have hw : R.unit Y m = Y * R.unit 1 m := by rw [unit,unit,one_mul,mul_div_assoc]
  have hd : 0 < R.unit Y m := hw.symm ▸ mul_pos hy (R.unit_one m)
  have ht : |(q m:ℝ) - R.unit Y m * R.center m| ≤ R.unit Y m * R.half m := by
    apply le_of_not_gt
    intro h
    apply hz
    refine prod_eq_zero (mem_univ m) ?_
    rw [atoms,Offset.weight,tent_off (mul_pos hd (R.profile hb le_rfl m).pos) h.le,zero_div]
  rw [div_div,← hw,div_sub' hd.ne',abs_div,abs_of_pos hd,div_le_iff₀ hd]
  simpa only [mul_comm] using ht

variable {R} {q : Mono n → ℝ} (h : R.Envelope q)
include h

lemma Envelope.root : |q (mon none none)| ≤ exp (-B p) := by
  simpa only [unit_root,div_one,center,ite_eq_right R.at_root,sub_zero,half,
    ↓reduceIte] using h (mon none none)

lemma Envelope.pair {m} (hm : R.designated m) :
    |q m * (T p:ℝ)^2 - exp (-B p)| ≤ exp (-B p)/4 := by
  have h0 : m ≠ mon none none := by rintro rfl;exact R.at_root hm
  simpa only [R.pair_unit _ hm,one_div,div_inv_eq_mul,center,ite_eq_left hm,half,ite_eq_right h0] using h m

lemma Envelope.rest {m} (hm : ¬ R.prominent m) :
    |q m| * R.length m ≤ sigma p := by
  have hu := h m
  have h0 : m ≠ mon none none := fun h' => hm (Or.inl h')
  have hp : ¬ R.designated m := fun h' => hm (Or.inr h')
  rw [center,ite_eq_right hp,sub_zero,half,ite_eq_right h0,ite_eq_right hp,abs_div,
    abs_of_pos (R.unit_one m),div_le_iff₀ (R.unit_one m),one_mul,unit,amount,
    ite_eq_right hm,one_mul,le_div_iff₀ (R.length_pos _)] at hu
  exact hu

end CoeffRow
end DN
end FourTerm
