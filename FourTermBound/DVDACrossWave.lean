module

public import FourTermBound.DVDAReadout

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

/-- Real lift of the negative frequency-space cross term. -/
def crossForm (I : Box) (V R : Matrix (Fin d) (Fin I.n) ℤ) : Bilin (Pt d) where
  toFun v :=
    { toFun := fun w => -(∑ i, ((row R w i:ℝ)*(row V v i:ℝ)) / (↑(4*I.H i:ℕ):ℝ))
      map_zero' := by simp
      map_add' := by
        intros
        simp only [map_add,Pi.add_apply,Int.cast_add,add_mul,add_div,sum_add_distrib,neg_add] }
  map_zero' := by apply AddMonoidHom.ext; intro w; simp
  map_add' _ _ := by
    apply AddMonoidHom.ext
    intro w
    simp only [AddMonoidHom.add_apply,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
      map_add,Pi.add_apply,Int.cast_add,mul_add,add_div,sum_add_distrib,neg_add]

lemma cross_wave (I : Box) (V R : Matrix (Fin d) (Fin I.n) ℤ) (v w : Pt d) :
    wave (crossForm I V R v w) = conj ((pairing I).χ (direction I R w) (direction I V v)) := by
  change wave (-(∑ i, ((row R w i:ℝ)*(row V v i:ℝ)) / (↑(4*I.H i:ℕ):ℝ))) =
    conj (character I _ _)
  rw [wave.neg,wave.sum,character]
  congr 1
  apply prod_congr rfl
  intro i _
  change _ = e (pad I (row R w) i*pad I (row V v) i)
  rw [pad_apply,pad_apply,← Int.cast_mul (α:=ZMod (4*I.H i)),e_int,Int.cast_mul]

end DG.Progression
end FourTerm
