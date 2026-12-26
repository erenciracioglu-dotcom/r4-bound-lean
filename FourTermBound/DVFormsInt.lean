module

public import FourTermBound.DVDirections

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing
namespace CY
open DQ
variable {j s n a d k m p e q : ℕ} {D : System j s n a d k} {W : Inverse D}

abbrev Form (m : ℕ) := Fin m → Pt m
def symm (F : Form m) : Form m := fun i j => F i j + F j i
def value (F : Form m) (x : Pt m) := pairing x (linear F x)
def polar (F : Form m) (x y : Pt m) := pairing x (linear (symm F) y)
def combine {ι : Type} [Fintype ι] (V : ι → Pt m) (c : ι → ℤ) : Pt m :=
  fun j => ∑ i, c i * V i j

variable {ι : Type} [Fintype ι]
lemma pairing_combine (V : ι → Pt m) (c : ι → ℤ) (x : Pt m) :
    pairing (combine V c) x = ∑ i, c i * pairing (V i) x := by
  simp only [pairing,combine,sum_mul,mul_assoc,mul_sum]
  rw [sum_comm]

lemma linear_combine (V : ι → Pt m) (c : ι → ℤ) (L : Fin n → Pt m) :
    linear L (combine V c) = combine (fun i => linear L (V i)) c := by
  ext i
  simp only [linear,combine,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma polar_eq (F : Form m) (x y : Pt m) :
    polar F x y = pairing x (linear F y) + pairing y (linear F x) := by
  simp only [polar,pairing,linear,symm,add_mul,sum_add_distrib,mul_add,mul_sum]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma polar_comm (F : Form m) (x y : Pt m) : polar F x y = polar F y x := by
  rw [polar_eq,polar_eq,add_comm]

lemma polar_add (F : Form m) (x y z : Pt m) :
    polar F (x+y) z = polar F x z + polar F y z := pairing_add _ _ _

lemma polar_smul (F : Form m) (u : ℤ) (x y : Pt m) :
    polar F (u • x) y = u * polar F x y := pairing_smul _ _ _

lemma polar_times (F : Form m) (u : ℕ) (x y : Pt m) :
    polar F (times u x) y = u * polar F x y := pairing_times _ _ _

lemma polar_combine (F : Form m) (V : ι → Pt m) (c : ι → ℤ) (x : Pt m) :
    polar F (combine V c) x = ∑ i, c i * polar F (V i) x := pairing_combine _ _ _

lemma value_add (F : Form m) (x y : Pt m) :
    value F (x+y) = value F x + value F y + polar F x y := by
  simp only [value,linear_add,pairing_add,polar_eq]
  simp only [pairing,Pi.add_apply,mul_add,sum_add_distrib]
  ring

lemma value_smul (F : Form m) (u : ℤ) (x : Pt m) :
    value F (u • x) = u^2 * value F x := by
  simp only [value,linear,pairing,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma value_times (F : Form m) (u : ℕ) (x : Pt m) :
    value F (times u x) = (u:ℤ)^2 * value F x := value_smul _ _ _

end CY
end FourTerm
