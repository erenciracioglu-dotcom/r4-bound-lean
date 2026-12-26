module

public import FourTermBound.DVProductBasis

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Cubes
namespace Count
open DM
variable {n j l m q : ℕ} {H G : AddSubgroup (Pt j)} {i : Fin j} {x : Pt j}
variable {L : ℕ} {b r : ℝ}
variable {F : Table n j → ℤ} {u : Fin n → Var j} {ε : ℝ}
open Matrix
variable {e : Moving j × Bool → Fin n}

def root (j : ℕ) : Pos j := .inl none

def byColumn (j : ℕ) (r : Pos j → ℤ) (g : Moving j → Pos j → ℤ) : Pos j → Pos j → ℤ
  | .inl none => r
  | .inl (some i) => g (.inl i)
  | .inr p => g (.inr p)

def squareMatrix (e : Moving j × Bool → Fin n) (X : Table n j) : Matrix (Pos j) (Pos j) ℤ :=
  Matrix.of fun r c => byColumn j (unitAt (root j))
    (fun t => productCol (X (e (t,false))) (X (e (t,true)))) c r

lemma square_root (X : Table n j) (r : Pos j) : squareMatrix e X r (root j) = unitAt (root j) r :=
  rfl

lemma square_moving (X : Table n j) (r : Pos j) (t : Moving j) :
    squareMatrix e X r (location t) = productCol (X (e (t,false))) (X (e (t,true))) r := by
  cases t <;> rfl

lemma pos_cases (c : Pos j) : c = root j ∨ ∃ t, c = location t := by
  rcases c with (_|i)|p
  · exact Or.inl rfl
  · exact Or.inr ⟨.inl i,rfl⟩
  exact Or.inr ⟨.inr p,rfl⟩

lemma root_ne (t : Moving j) : root j ≠ location t := by
  cases t <;> simp [root,location]

lemma square_update (he : Function.Injective e) (X : Table n j) (t : Moving j) (v : Bool)
    (y : Col j) (g : Pos j → ℤ)
    (hg : productCol ((Function.update X (e (t,v)) y) (e (t,false)))
      ((Function.update X (e (t,v)) y) (e (t,true))) = g) :
    squareMatrix e (Function.update X (e (t,v)) y) = (squareMatrix e X).updateCol (location t) g := by
  ext r c
  rw [Matrix.updateCol_apply]
  rcases pos_cases c with rfl|⟨k,rfl⟩
  · rw [ite_eq_right (root_ne _),square_root,square_root]
  by_cases hk : k=t
  · subst k
    rw [square_moving,hg,ite_eq_left rfl]
  have hn : location k ≠ location t := fun hh => hk (loc_inj hh)
  have hf (a : Bool) : e (k,a) ≠ e (t,v) := fun h => hk (congrArg Prod.fst (he h))
  rw [ite_eq_right hn,square_moving,square_moving,Function.update_of_ne (hf false),
    Function.update_of_ne (hf true)]

def probes (d : Moving j × Bool ≃ Fin n) (i : Fin n) :=
  marks (d.symm i).1 (d.symm i).2

def productDet (e : Moving j × Bool → Fin n) (X : Table n j) := (squareMatrix e X).det

lemma product_slope (d : Moving j × Bool ≃ Fin n) : Slope (productDet d) (probes d) := by
  apply slope_of_det
  intro X i
  obtain ⟨⟨t,v⟩,rfl⟩ := d.surjective i
  refine ⟨location t,?_⟩
  cases v with
  | false =>
    refine ⟨productLeft (X (d (t,true))),fun y => square_update d.injective X t false y _ ?_⟩
    rw [Function.update_self,Function.update_of_ne (by simp)]
    rfl
  | true =>
    refine ⟨productRight (X (d (t,false))),fun y => square_update d.injective X t true y _ ?_⟩
    rw [Function.update_self,Function.update_of_ne (by simp)]
    rfl

lemma product_test (d : Moving j × Bool ≃ Fin n) :
    1 ≤ |(productDet d (testPoint (probes d)):ℝ)| := by
  have hh : squareMatrix d (testPoint (probes d)) = 1 := by
    ext r c
    rcases pos_cases c with rfl|⟨k,rfl⟩
    · rw [square_root,unitAt,Matrix.one_apply]
    rw [square_moving]
    simp only [testPoint,probes,Equiv.symm_apply_apply,product_basis,unitAt,Matrix.one_apply]
  simp [productDet,hh]

end Count
end Cubes
end FourTerm
