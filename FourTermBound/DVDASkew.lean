module

public import FourTermBound.DVCorrelationTransform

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

structure Form (G : Type) [AddCommGroup G] where
  F : G → G → ℂ
  norm : ∀ x y, ‖F x y‖ = 1
  add : ∀ x y z, F x (y+z) = F x y * F x z
  alt : ∀ x, F x x = 1
  swap : ∀ x y, F y x = conj (F x y)
  sub : ∀ x y z, F x (y-z) = F x y * conj (F x z)

variable (K : Form G)

lemma Form.plus (x y z : G) : K.F (x+y) z = K.F x z * K.F y z := by
  rw [K.swap z (x+y),K.add,map_mul,← K.swap,← K.swap]

lemma Form.pair (x u z : G) :
    K.F x (z-x-u)*conj (K.F u (z-x-u)) =
      K.F x z*conj (K.F u z)*conj (K.F x (u+u)) := by
  rw [K.sub,K.sub,K.sub,K.sub,K.alt,K.alt,K.add,K.swap x u]
  simp only [map_mul,map_one,starRingEnd_self_apply,mul_one]
  ring

lemma Form.transport (x y p q : G) :
    K.F x y * conj (K.F (x+p) (y+q)) =
      conj (K.F x q) * conj (K.F p y) * conj (K.F p q) := by
  have he : K.F x y * conj (K.F x y) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,K.norm]
    simp
  rw [K.plus,K.add,K.add]
  simp only [map_mul]
  linear_combination (conj (K.F x q)*conj (K.F p y)*conj (K.F p q))*he

def sumForm (B : Finset G) (a b c : G → ℂ) := ∑ x ∈ B, ∑ y ∈ B, a x*b y*c (x+y)

def twist (B : Finset G) (a b c : G → ℂ) :=
  ∑ x ∈ B, ∑ y ∈ B, a x*b y*c (x+y)*K.F x y

def projection (B : Finset G) (a c : G → ℂ) (y : G) :=
  ∑ x ∈ B, a x*c (x+y)*K.F x y

def dual (a c : G → ℂ) (z x : G) := a x * conj (c (z-x)) * K.F x z

def moment (B : Finset G) (g : G → ℂ) :=
  ∑ x ∈ B, ∑ y ∈ B, g x * conj (g y) * conj (K.F x (y+y))

def UnitOn (B : Finset G) (a : G → ℂ) := ∀ x ∈ B, ‖a x‖ ≤ 1

def Flat (B : Finset G) (c : G → ℂ) (L : ℝ) :=
  ∀ a b, UnitOn B a → UnitOn B b → ‖sumForm B a b c‖ ≤ L

structure Domain (B D : Finset G) (c : G → ℂ) : Prop where
  sub : B ⊆ D
  shift : ∀ x ∈ B, ∀ y, c (x+y) ≠ 0 → y ∈ D
  add : ∀ x ∈ B, ∀ y, c (y-x) ≠ 0 → y ∈ D
  pair : ∀ x ∈ B, ∀ y ∈ B, y-x ∈ D
  twice : ∀ x ∈ B, ∀ y ∈ B, y+y-x ∈ D
  unique : ∀ x ∈ B, ∀ y ∈ B, x+x = y+y → x = y

end DG.Skew
end FourTerm
