module

public import FourTermBound.DVQuadraticFiber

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

abbrev Word (n : ℕ) := Mono n → ℤ

def pool (Y : ℝ) := box (R.unit Y) 3
def price (Y : ℝ) (z : Word n) := ∏ m, R.atoms Y m (z m)

theorem all_samples (hB : 100 ≤ B p) (hP : E p ≤ P p) (hw : R.Wide Y)
    (m : Mono n) : Sample (R.unit Y m) (2*B p^6+3) (R.atoms Y m) := by
  apply R.sample hB le_rfl _ m
  intro k
  apply le_trans _ (R.width hB hP hw k)
  apply (mul_le_mul_of_nonneg_right
    (by linarith only [add_one_le_exp 1] : 2 ≤ exp 1) (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  have ht : B p^6 ≤ E p := by
    rw [E]
    exact pow_le_pow_right₀ (by linarith only [hB]) (by decide)
  linarith only [ht,hP,hB,(E_size hB).1]

theorem price_nn (hB : 100 ≤ B p) (hP : E p ≤ P p) (hw : R.Wide Y) (z : Word n) :
    0 ≤ R.price Y z :=
  prod_nonneg fun m _ => (R.all_samples hB hP hw m).nn _

lemma total_general {ι : Type} [Fintype ι] {w : ι → ℤ → ℝ} {d : ι → ℝ} {a : ℝ}
    (hw : ∀ i, Sample (d i) a (w i)) :
    ∑ z ∈ FiberSum.box d 3, (∏ i, w i (z i)) = 1 := by
  have hh := prod_univ_sum (fun i => FiberSum.interval (3*d i)) (fun i x => w i x)
  simp_rw [(hw _).total] at hh
  simp only [prod_const_one] at hh
  exact hh.symm

theorem price_total (hB : 100 ≤ B p) (hP : E p ≤ P p) (hw : R.Wide Y) :
    ∑ z ∈ R.pool Y, R.price Y z = 1 :=
  total_general (R.all_samples hB hP hw)

theorem price_event (X : Table n j) (Y : ℝ) (z : Pos j → ℤ) :
    Y^Fintype.card (Pos j) *
      ∑ u ∈ R.pool Y, (if (quadratics X).mulVec u=z then R.price Y u else 0) =
        R.discrete Y X z := by
  rw [discrete,event,pool]
  simp only [mul_ite,mul_one,mul_zero,price]

end CoeffRow
end DN
end FourTerm
