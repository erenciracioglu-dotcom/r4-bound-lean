module

public import FourTermBound.DVAnchor

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DM
namespace Cube
open Grid
variable {κ ι : Type} [Fintype κ] {d : ℕ} {W : Kernel d} {R : κ → κ → Pt d}
  {Z : Space W κ} {v : Option ι → κ → ℤ}

def test (R : κ → κ → Pt d) (a c : κ → ℤ) (z : Vec d) :=
  rowValue (contract R a c) z

lemma test_symm (R : κ → κ → Pt d) (a c : κ → ℤ) (z : Vec d) :
    test R a c z = test R c a z := by
  have eq : contract R a c = contract R c a := by
    funext j
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [test,eq]
  rfl

def onLeft (R : κ → κ → Pt d) (c : κ → ℤ) (z : Vec d) : (κ → ℤ) →+ ℝ where
  toFun a := test R a c z
  map_zero' := by simp [test,rowValue,contract]
  map_add' a a' := by
    have eq : contract R (a+a') c = contract R a c + contract R a' c := by
      funext j
      simp only [contract,Pi.add_apply,← sum_add_distrib]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    simp only [test,eq,rowValue,Pi.add_apply,Int.cast_add,add_mul,sum_add_distrib]

def evaluate (u : Pt d) : Vec d →ₗ[ℝ] ℝ where
  toFun z := rowValue u z
  map_add' x y := by simp only [rowValue,Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' c z := by
    simp only [rowValue,Pi.smul_apply,smul_eq_mul,mul_sum,RingHom.id_apply]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

def cross (Z : Space W κ) (x y : κ → ℤ) : Vec d :=
  ∑ s, ∑ t, ((x s:ℝ)*y t) • Z.val s t

lemma cross_diag (Z : Space W κ) (x : κ → ℤ) : cross Z x x = readAt Z.val x := by
  funext k
  simp only [cross,Vec,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,readAt]

lemma cross_swap (Z : Space W κ) (x y : κ → ℤ) : cross Z x y = cross Z y x := by
  unfold cross
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [symmetric Z,mul_comm]

lemma cross_add (Z : Space W κ) (x y z : κ → ℤ) :
    cross Z (x+y) z = cross Z x z + cross Z y z := by
  simp only [cross,Pi.add_apply,Int.cast_add,add_mul,add_smul,sum_add_distrib]

lemma cross_add' (Z : Space W κ) (x y z : κ → ℤ) :
    cross Z x (y+z) = cross Z x y + cross Z x z := by
  rw [cross_swap,cross_add,cross_swap Z y,cross_swap Z z]

lemma test_cross (R : κ → κ → Pt d) (a c : κ → ℤ) (Z : Space W κ) (x y : κ → ℤ) :
    test R a c (cross Z x y) = ∑ s, ∑ t, (x s:ℝ)*y t*test R a c (Z.val s t) := by
  change evaluate (contract R a c) (cross Z x y) = _
  simp only [cross,map_sum,map_smul,smul_eq_mul]
  rfl

end Cube
end DM
end FourTerm
