module

public import FourTermBound.DVDiagonal
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.MvPolynomial.CommRing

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

open MvPolynomial Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem eval_rank (F : ι → MvPolynomial (Fin n) ℤ) (z : ι → Pt n)
    (hd : ∀ j, (F j).totalDegree ≤ d)
    (h : (Matrix.of (fun i j => eval (z i) (F j))).det ≠ 0) :
    Fintype.card ι ≤ (d+1)^n := by
  let S := univ.biUnion fun j => (F j).support
  have hs (j : ι) : (F j).support ⊆ S := subset_biUnion_of_mem (fun j => (F j).support) (mem_univ j)
  have he (x : S) (i : Fin n) : x.val i ≤ d := by
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp x.property
    exact (monomial_le_degreeOf i hj).trans ((degreeOf_le_totalDegree (F j) i).trans (hd j))
  let φ (x : S) (i : Fin n) : Fin (d+1) := ⟨x.val i,Nat.lt_succ_of_le (he x i)⟩
  have hi : Function.Injective φ := by
    intro x y hh
    exact Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun hh i))
  have hc := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at hc
  let L : Matrix ι S ℤ := Matrix.of fun i x => ∏ t ∈ x.val.support, z i t ^ x.val t
  let R : Matrix S ι ℤ := Matrix.of fun x j => (F j).coeff x.val
  let M := Matrix.of (fun i j => eval (z i) (F j))
  have hm : M = L * R := by
    ext i j
    rw [Matrix.mul_apply]
    change eval (z i) (F j) = ∑ x : S, (∏ t ∈ x.val.support, z i t ^ x.val t) * (F j).coeff x.val
    rw [MvPolynomial.eval_eq]
    have hr := sum_subset (hs j) (f:=fun x => (F j).coeff x * ∏ t ∈ x.support, z i t ^ x t)
      (fun x _ hx => by rw [notMem_support_iff.mp hx,zero_mul])
    rw [hr,← sum_attach]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  have ht := rank_mul_eq_left_of_det_ne_zero M (1 : Matrix ι ι ℤ) h
  rw [one_mul,rank_one] at ht
  rw [← ht,hm]
  exact (rank_mul_le_left L R).trans (L.rank_le_card_width.trans hc)

end CY
end FourTerm
