module

public import FourTermBound.DVCoeffMode

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DM
open Grid
variable {κ : Type} {d : ℕ} {I : Box} {U : Fiber I d} {W : Kernel d}

/-- Symmetric polar coefficients taking values in W. -/
def space (W : Kernel d) (κ : Type) : Submodule ℝ (κ → κ → Vec d) where
  carrier := {Z | (∀ i j, W.mem (Z i j)) ∧ ∀ i j, Z i j = Z j i}
  zero_mem' := ⟨fun _ _ _ => by simp [rowValue],fun _ _ => rfl⟩
  add_mem' := by
    intro X Y hX hY
    refine ⟨?_,fun i j => congrArg₂ (· + ·) (hX.2 i j) (hY.2 i j)⟩
    intro i j r
    simpa only [rowValue,Pi.add_apply,mul_add,sum_add_distrib,zero_add] using
      congrArg₂ (· + ·) (hX.1 i j r) (hY.1 i j r)
  smul_mem' := by
    intro c X hX
    refine ⟨?_,fun i j => congrArg (fun z => c • z) (hX.2 i j)⟩
    intro i j r
    simpa only [rowValue,Pi.smul_apply,smul_eq_mul,mul_sum,
      mul_left_comm (↑(W.rows r _):ℝ) c,mul_zero] using
      congrArg (fun z => c*z) (hX.1 i j r)

abbrev Space (W : Kernel d) (κ : Type) := ↥(space W κ)

def lifted [DecidableEq κ] {R : ℝ} (h : Ranked U R) (o : κ) (X : Panel I.n κ) : Space U.W κ :=
  ⟨polar o U X,polar_inside h o X,polar_swap o U X⟩

lemma inside (X : Space W κ) (s t : κ) : W.mem (X.val s t) := X.property.1 s t
lemma symmetric (X : Space W κ) (s t : κ) : X.val s t = X.val t s := X.property.2 s t

abbrev size (κ : Type) [Fintype κ] (d : ℕ) := Fintype.card (κ × κ × Fin d)

variable [Fintype κ]
def pack (D : ℕ) (X : Space W κ) : Vec (size κ d) :=
  fun i =>
    let a := (Fintype.equivFin (κ × κ × Fin d)).symm i
    X.val a.1 a.2.1 a.2.2 / D

def unpack (κ : Type) [Fintype κ] (d : ℕ) (u : Pt (size κ d)) (s t : κ) (j : Fin d) :=
  u (Fintype.equivFin (κ × κ × Fin d) (s,t,j))

lemma pack_apply (X : Space W κ) (D : ℕ) (s t : κ) (j : Fin d) :
    pack D X (Fintype.equivFin (κ × κ × Fin d) (s,t,j)) = X.val s t j / D := by
  simp only [pack,Equiv.symm_apply_apply]

lemma packed_character (X : Space W κ) (D : ℕ) (u : Pt (size κ d)) :
    wave (rowValue u (pack D X)) = character (unpack κ d u) D X.val := by
  unfold character
  congr 1
  let e := Fintype.equivFin (κ × κ × Fin d)
  unfold rowValue
  rw [← Equiv.sum_comp e]
  simp only [e,pack_apply,Fintype.sum_prod_type,← mul_div_assoc]
  unfold pair rowValue unpack
  simp only [div_eq_mul_inv,sum_mul]

lemma pack_small {R : ℝ} {u : Pt (size κ d)} (h : smallRow u R) (s t : κ) :
    smallRow (unpack κ d u s t) R := fun _ => h _

lemma size_eq : size κ d = Fintype.card κ * (Fintype.card κ * d) := by
  simp only [size,Fintype.card_prod,Fintype.card_fin]

end DM
end FourTerm
