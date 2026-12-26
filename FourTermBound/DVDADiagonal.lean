module

public import FourTermBound.DVDACrossWave
public import FourTermBound.DVDAPacket

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Matrix
namespace DG.Progression
open Mesh
variable {d n : ℕ} {I : Box} {b r s : ℝ}
  {V : Matrix (Fin d) (Fin I.n) ℤ} {M : Fin d → ℕ} {u v : Pt d}
  {p q : Pt (d+I.n)} {x y c : Pt I.n} {Y : Table (d+I.n)} {ω : Vec (d+I.n)}

attribute [local irreducible] npowRec

open scoped ComplexConjugate
open Skew
variable {W : Padded I → ℝ} {h ξ : Padded I} {a₁ a₂ : Pt d → ℂ}
  {R : Matrix (Fin d) (Fin I.n) ℤ}

open Derivatives
variable {p₀ : Padded I × Padded I} {z : Padded I} {η : Pt d → ℂ}

def joint (I : Box) (V R : Matrix (Fin d) (Fin I.n) ℤ) (w : Pt d) :=
  (direction I V w,direction I R w)

def first (I : Box) (V : Matrix (Fin d) (Fin I.n) ℤ) (z ξ : Padded I)
    (W : Padded I → ℝ) (v : Pt d) :=
  conj (W (z+direction I V v):ℂ) * conj ((pairing I).χ ξ (z+direction I V v))

def second (I : Box) (R : Matrix (Fin d) (Fin I.n) ℤ) (z : Padded I)
    (η : Pt d → ℂ) (w : Pt d) :=
  η w * conj ((pairing I).χ (direction I R w) z)

lemma first_cap (hw : ∀ x, |W x| ≤ 1) : UnitOn (box M 1) (first I V z ξ W) := by
  intro x _
  rw [first,norm_mul,RCLike.norm_conj,RCLike.norm_conj,Pairing.norm,mul_one,
    Complex.norm_real,Real.norm_eq_abs]
  exact hw _

lemma second_cap (he : ∀ x, ‖η x‖ ≤ 1) : UnitOn (box M 1) (second I R z η) := by
  intro x _
  rw [second,norm_mul,RCLike.norm_conj,Pairing.norm,mul_one]
  exact he _

lemma pair_split {G : Type} [AddCommGroup G] (C : Pairing G) (a b x y : G) :
    C.χ (a+b) (x+y) = C.χ a (x+y) * (C.χ b x * C.χ b y) := by
  rw [C.symm (a+b),C.add,C.symm _ a,C.symm _ b,C.add b]

lemma diagonal (V R : Matrix (Fin d) (Fin I.n) ℤ) (M : Fin d → ℕ)
    (z : Padded I) (p₀ : Padded I × Padded I) (W : Padded I → ℝ) (η : Pt d → ℂ) :
    packet (pairing I) (fun x => W x) (box M 1) (direction I V)
      (fun w => p₀ + joint I V R w) η z =
    mixed (crossForm I V R) (box M 1) (first I V z p₀.2 W) (second I R z η)
      (restricted I V M (z+p₀.1) W) := by
  apply sum_congr rfl
  intro v hv
  apply sum_congr rfl
  intro w hw
  simp only [entry,Pairing.diff,joint,Prod.fst_add,Prod.snd_add,first,second,restricted,
    ite_eq_left (double_box hv hw),map_add,pair_split,map_mul,cross_wave]
  rw [show z+direction I V v+(p₀.1+direction I V w) =
      z+p₀.1+(direction I V v+direction I V w) by abel]
  ring

end DG.Progression
end FourTerm
