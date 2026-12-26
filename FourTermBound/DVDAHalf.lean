module

public import FourTermBound.DVDAUntwist
public import FourTermBound.DVReindex

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open scoped ComplexConjugate
namespace DG.Skew
variable {G : Type} [AddCommGroup G] {A B D : Finset G} {a b c : G → ℂ}
  {x y w z : G} {L t : ℝ}

variable {d : ℕ}

abbrev Bilin (G : Type) [AddCommGroup G] := G →+ G →+ ℝ

def quadratic (m : Bilin G) (x : G) := (1/2:ℝ)*m x x
def skew (m : Bilin G) (x y : G) := (1/2:ℝ)*(m x y-m y x)

lemma split (m : Bilin G) (x y : G) :
    m x y = -(quadratic m x) + -(quadratic m y) + quadratic m (x+y) + skew m x y := by
  simp only [quadratic,skew,map_add,AddMonoidHom.add_apply]
  ring

def form (m : Bilin G) : Form G where
  F x y := wave (skew m x y)
  norm _ _ := wave.norm _
  add x y z := by
    rw [← wave.add]
    congr 1
    simp only [skew,map_add,AddMonoidHom.add_apply]
    ring
  alt x := by rw [skew,sub_self,mul_zero,wave.zero]
  swap x y := by
    rw [← wave.neg]
    congr 1
    unfold skew
    ring
  sub x y z := by
    rw [← wave.sub]
    congr 1
    simp only [skew,map_sub,AddMonoidHom.sub_apply]
    ring

lemma ordinary (m : Bilin (Pt d)) : Quadratic (quadratic m) := by
  have he : quadratic m = fun x => (1/2:ℝ) * ∑ i, m x (axis i) * x i :=
    funext fun x => congrArg ((1/2:ℝ) * ·) (hom_form (m x) x)
  rw [he]
  apply Quadratic.mul_left
  apply Quadratic.sum
  intro i
  let l : Pt d →+ ℝ :=
    { toFun := fun x => m x (axis i)
      map_zero' := by simp
      map_add' := by intros; simp }
  exact (Affine.hom l).product (Affine.coord i)

def mixed (m : Bilin G) (B : Finset G) (a b c : G → ℂ) :=
  ∑ x ∈ B, ∑ y ∈ B, a x*b y*c (x+y)*wave (m x y)

def absorb (m : Bilin G) (a : G → ℂ) (x : G) := a x * wave (-(quadratic m x))
def raised (m : Bilin G) (c : G → ℂ) (x : G) := c x * wave (quadratic m x)

lemma absorb_cap (m : Bilin G) (ha : UnitOn B a) : UnitOn B (absorb m a) := by
  intro x hx
  rw [absorb,norm_mul,wave.norm,mul_one]
  exact ha x hx

lemma raise_cap (m : Bilin G) (hc : ∀ x, ‖c x‖ ≤ 1) (x) : ‖raised m c x‖ ≤ 1 := by
  rw [raised,norm_mul,wave.norm,mul_one]
  exact hc x

lemma shape (m : Bilin G) (B : Finset G) (a b c : G → ℂ) :
    mixed m B a b c = twist (form m) B (absorb m a) (absorb m b) (raised m c) := by
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rw [split m x y,wave.add,wave.add,wave.add]
  simp only [absorb,raised,form]
  ring

end DG.Skew
end FourTerm
