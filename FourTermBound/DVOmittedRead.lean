module

public import FourTermBound.DVOutputSites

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

open DT

variable {A : Chart p w U}

namespace LiftLaw
open Cubes Cubes.Count FiberSum FiberSum.Split Matrix
variable (call : Call p C δ w t I f U) {j : ℕ}
  {D : Products p A.a (DS.rest p A.a)} {hj : j ≤ 3} {X : Table A.total j}
  {x : LongTable A j} {y : ActualTable A j} {V : Progressions A.total}

variable {Z Z' : Table I.n j} {r : ℝ}

variable {q : ℕ} {e : Assign A j q} {m₀ : Assign A j (modulus x)}
  {Φ : Table A.total j → A.Coeff → ℝ} {g : Face j → Pt I.n → ℂ}

variable {y₀ : ActualTable A j}


variable {i : Fin A.a} {Y : ℝ}

variable {o : Fin A.o} {z z' : Pt I.n}

lemma omitted_value (hz : z ∈ I.sites) (hn : here A z) (o : Fin A.o) :
    A.e o (normalizedError A z) = (readHeight A (A.O o) z:ℝ) / A.N o := by
  have h := A.loc z hz
  have he : Grid.value (chartPolys U (idCut I) A.b) z = fun k => (U.C k).eval z - A.b k := by
    funext k
    simp only [Grid.value,chartPolys,Quad.minus_eval,Quad.pull_eval,idCut_at]
  rw [he] at h
  exact h hn o

lemma omitted_word (hz : Z ∈ siteCubes I j) (hn : Near A Z) (o : Fin A.o) :
    realWord A (A.e o) Z = FiberSum.target (A.N o) (integerWord A (A.O o) Z) := by
  funext k
  simp only [realWord,FiberSum.target,integerWord,Series.extract,Int.cast_sum,
    Int.cast_mul,Finset.sum_div]
  apply sum_congr rfl
  intro s _
  rw [omitted_value (site_mem hz s) (hn s) o,mul_div_assoc]

lemma increase (hb : 100 ≤ b) {l m : ℕ} (h : l ≤ m) : exp (b^l) ≤ exp (b^m) :=
  exp_monotone (pow_le_pow_right₀ (by linarith only [hb]) h)

lemma word_cost (hB : 100 ≤ B p) (hb : B p ≤ b) :
    32*exp (B p^10) ≤ exp (b^11) := by
  have hh := hB.trans hb
  apply (mul_le_mul (by linarith only [add_one_le_exp b,hh] : 32 ≤ exp b)
    (exp_monotone (pow_le_pow_left₀ (by linarith only [hB]) hb 10))
    (exp_pos _).le (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  linarith only [power_step hh (by decide : 10 < 11),
    le_self_pow₀ (by linarith only [hh] : 1 ≤ b) (by decide : (10:ℕ) ≠ 0),hh]

lemma omitted_cap (hb : B p ≤ b) (hj : j ≤ 3) (o : Fin A.o) :
    A.N o ^ Fintype.card (Pos j) ≤ exp (b^2) := by
  obtain ⟨hn,ht⟩ := A.omitted o
  apply (pow_le_pow_left₀ hn.le ht _).trans
  rw [← exp_nat_mul,exp_le_exp]
  have h7 : (Fintype.card (Pos j):ℝ) ≤ 7 := by
    exact_mod_cast (show Fintype.card (Pos j) ≤ 7 by interval_cases j <;> decide)
  have hh := power_step (A.big.trans hb) (by decide : 1 < 2)
  rw [pow_one] at hh
  linarith only [mul_le_mul_of_nonneg_right h7 (by linarith only [A.big] : 0 ≤ 10*B p),
    hh,hb,A.big]

lemma omitted_unit (hb : B p ≤ b) (o : Fin A.o) :
    A.N o ≤ exp (b^2) := by
  apply (A.omitted o).2.trans
  rw [exp_le_exp]
  have hh := power_step (A.big.trans hb) (by decide : 1 < 2)
  rw [pow_one] at hh
  linarith only [hh,hb,A.big]

lemma omitted_move (hb : B p ≤ b) (hj : j ≤ 3) (hz : Z ∈ siteCubes I j) (hn : Near A Z)
    (hz' : Z' ∈ siteCubes I j) (hn' : Near A Z') (hr : 0 ≤ r) (hm : Move A Z Z' r)
    (o : Fin A.o) (k : Pos j) :
    |(integerWord A (A.O o) Z k:ℝ) - integerWord A (A.O o) Z' k| ≤ exp (b^12)*r := by
  have hh := (real_word_lip hj (A.lip o) hr hm k).trans
    (mul_le_mul_of_nonneg_right (word_cost A.big hb) hr)
  rw [omitted_word hz hn o,omitted_word hz' hn' o,FiberSum.target,FiberSum.target,← sub_div,
    abs_div,abs_of_pos (A.omitted o).1,div_le_iff₀ (A.omitted o).1] at hh
  apply hh.trans
  rw [mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ hr
  exact (mul_le_mul_of_nonneg_left (omitted_unit hb o) (exp_pos _).le).trans
    (two_cost (A.big.trans hb) (by decide) (by decide))

end LiftLaw
end DN
end FourTerm
