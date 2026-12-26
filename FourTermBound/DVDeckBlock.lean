module

public import FourTermBound.DVDeckProjection
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace FiberSum
open Matrix
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β]
  {A : Matrix α α ℤ} {B : Matrix α β ℤ} {z : α → ℤ} {x : β → ℤ}

namespace Cover
open MeasureTheory
open scoped ENNReal
variable {s : Finset (β → ℤ)} {w : α → ℤ}

namespace Block
variable {γ : Type} [Fintype γ] [DecidableEq γ]

def take {S : Type} (v : α × γ → S) (i : γ) (a : α) := v (a,i)

def wide (γ : Type) [DecidableEq γ] (B : Matrix α β ℤ) : Matrix (α × γ) (β × γ) ℤ :=
  blockDiagonal fun _ => B

omit [Fintype α] [DecidableEq α] in
lemma take_mul (B : Matrix α β ℤ) (x : β × γ → ℤ) (i : γ) :
    take ((wide γ B).mulVec x) i = B.mulVec (take x i) := by
  funext a
  simp [take,wide,mulVec,dotProduct,Fintype.sum_prod_type,blockDiagonal_apply,ite_mul]

omit [Fintype α] [DecidableEq α] in
lemma take_real (B : Matrix α β ℤ) (x : β × γ → ℝ) (i : γ) :
    take ((real (wide γ B)).mulVec x) i = (real B).mulVec (take x i) := by
  funext a
  simp [take,wide,real,mulVec,dotProduct,Fintype.sum_prod_type,blockDiagonal_apply,ite_mul]

omit [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ] in
lemma ext {S : Type} {x y : α × γ → S} (h : ∀ i, take x i = take y i) : x = y := by
  funext p
  exact congrFun (h p.2) p.1

omit [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ] in
lemma take_add {S : Type} [Add S] (x y : α × γ → S) (i : γ) :
    take (x+y) i = take x i + take y i := rfl

lemma mem {z : α × γ → ℤ} :
    z ∈ lattice (wide γ A) (wide γ B) ↔ ∀ i, take z i ∈ lattice A B := by
  simp only [mem_lattice]
  constructor
  · rintro ⟨x,v,rfl⟩ i
    exact ⟨take x i,take v i,by rw [take_add,take_mul,take_mul]⟩
  intro h
  choose x v hv using h
  refine ⟨fun p => x p.2 p.1,fun p => v p.2 p.1,ext fun i => ?_⟩
  rw [take_add,take_mul,take_mul]
  exact hv i

omit [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ] in
lemma onto : Function.Surjective (take (α:=α) (γ:=γ) (S:=ℤ)) :=
  fun v => ⟨fun p => v p.2 p.1,rfl⟩

lemma index (γ : Type) [Fintype γ] [DecidableEq γ] (A : Matrix α α ℤ) (B : Matrix α β ℤ) :
    (lattice (wide γ A) (wide γ B)).index = (lattice A B).index ^ Fintype.card γ := by
  let φ : (α × γ → ℤ) →+ (γ → α → ℤ) := ⟨⟨take,rfl⟩,fun _ _ => rfl⟩
  have he : lattice (wide γ A) (wide γ B) =
      (AddSubgroup.pi Set.univ fun _ : γ => lattice A B).comap φ := by
    ext z
    rw [mem,AddSubgroup.mem_comap,AddSubgroup.mem_pi]
    simp only [Set.mem_univ,forall_true_left]
    rfl
  rw [he,AddSubgroup.index_comap_of_surjective _ (show Function.Surjective φ from onto),
    AddSubgroup.index_pi,Finset.prod_const,Finset.card_univ]

omit [Fintype β] in
lemma det (γ : Type) [Fintype γ] [DecidableEq γ] (A : Matrix α α ℤ) :
    (wide γ A).det = A.det ^ Fintype.card γ := by
  rw [wide,det_blockDiagonal,prod_const,card_univ]

end Block
end Cover
end FiberSum
end FourTerm
