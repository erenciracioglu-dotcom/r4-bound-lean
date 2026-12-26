module

public import FourTermBound.DVScaledTent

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


variable (call : Call p C δ w t I f U) {x y : ℝ}


include call

lemma real_input_pair (h : R.Short) (hd : (n:ℝ) ≤ B p) (hr : 0 ≤ r)
    {x y : Mono n → ℝ} (hm : ∀ m, |x m-y m| ≤ exp (10*P p)*r) :
    PairBound (P p^4) r (R.realInput x) (R.realInput y) := by
  have he : (Fintype.card (Mono n):ℝ) ≤ 2*P p := by
    linarith only [num_words call hd,call.high_P]
  exact pair_product call (k:=2) (x:=fun m => Stretch.adjust (R.unit 1) R.realBump m (x m))
    (y:=fun m => Stretch.adjust (R.unit 1) R.realBump m (y m)) he hr
    fun m => R.real_pair call h m hr (hm m)

lemma price_away (hw : R.Wide Y) (z : Word n) (hz : z ∉ R.pool Y) :
    R.price Y z = 0 := by
  rw [pool,box_mem] at hz
  obtain ⟨m,hm⟩ := not_forall.mp hz
  exact prod_eq_zero (mem_univ m)
    ((R.all_samples call.forecast.large (LiftLaw.base_time call) hw m).out _ (fun h => hm ((int_mem _).mp h)))

lemma price_pair (h : R.Short) (hd : (n:ℝ) ≤ B p)
    (hy : 0 < Y) (hw : R.Wide Y) (hr : 0 ≤ r)
    {x y : Word n} (hm : ∀ m, |(x m:ℝ)-y m| ≤ Y*(exp (10*P p)*r)) :
    PairBound (P p^4) r (Y^Fintype.card (Mono n) * R.price Y x)
      (Y^Fintype.card (Mono n) * R.price Y y) := by
  have he : (Fintype.card (Mono n):ℝ) ≤ 2*P p := by
    linarith only [num_words call hd,call.high_P]
  have ht := pair_product call (k:=2) (x:=fun m => Y * R.atoms Y m (x m))
    (y:=fun m => Y * R.atoms Y m (y m)) he hr
    fun m => R.integer_pair call h hy hw m hr (hm m)
  simpa only [prod_mul_distrib,prod_const,card_univ,price] using ht

lemma price_cap (hw : R.Wide Y) (z : Word n) : |R.price Y z| ≤ 1 := by
  have ht := R.price_nn call.forecast.large (LiftLaw.base_time call) hw
  rw [abs_of_nonneg (ht _)]
  by_cases h : z ∈ R.pool Y
  · exact (single_le_sum (f:=R.price Y) (fun i _ => ht i) h).trans_eq
      (R.price_total call.forecast.large (LiftLaw.base_time call) hw)
  rw [R.price_away call hw _ h]
  exact zero_le_one

end CoeffRow
end DN
end FourTerm
