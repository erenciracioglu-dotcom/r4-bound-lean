module

public import FourTermBound.DVDAVertical

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open scoped ComplexConjugate
namespace DG.Derivatives
open Pairing
variable {G : Type} [AddCommGroup G] [Fintype G]
  {C : Pairing G} {f : G → ℂ} {x y z : G × G} {A : Finset (G × G)} {t ε r b : ℝ}

open scoped Pointwise

variable {U S : Finset (G × G)} {k : ℕ}

def quiet (C : Pairing G) (S : Finset (G × G)) (u : G) :=
  S.filter fun x => ‖C.χ x.2 u-1‖ ≤ 1/2

omit [Fintype G] in
lemma few (C : Pairing G) (S : Finset (G × G)) (u : G)
    (h : ∑ x ∈ S, (C.χ x.2 u).re ≤ 0) :
    ((quiet C S u).card:ℝ) ≤ (3/4)*(S.card:ℝ) := by
  have hh (x : G × G) : (if ‖C.χ x.2 u-1‖ ≤ 1/2 then (3:ℝ) else 0) ≤ 2*(C.χ x.2 u).re+2 := by
    split
    next he =>
      have ht := abs_le.mp ((Complex.abs_re_le_norm _).trans he)
      rw [Complex.sub_re,Complex.one_re] at ht
      linarith only [ht]
    linarith only [abs_le.mp ((Complex.abs_re_le_norm _).trans_eq (C.norm x.2 u))]
  have ht := sum_le_sum (s:=S) fun x _ => hh x
  rw [← sum_filter,sum_add_distrib,← mul_sum,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at ht
  unfold quiet
  linarith only [h,ht,Nat.cast_nonneg (α:=ℝ) S.card]

lemma detect (C : Pairing G) (A : Finset (G × G)) :
    ∃ u : G, ((quiet C (vertical A) u).card:ℝ) ≤ (3/4)*(vertical A).card := by
  have ht : (∑ u : G, ∑ x ∈ vertical A, (C.χ x.2 u).re) = 0 := by
    rw [sum_comm]
    apply sum_eq_zero
    intro x hx
    rw [← Complex.re_sum,C.orthogonal,ite_eq_right (mem_filter.mp hx).2.2,Complex.zero_re]
  by_contra! he
  apply ne_of_gt _ ht
  apply sum_pos _ univ_nonempty
  intro u _
  exact lt_of_not_ge (fun hu => (he u).not_ge (few _ _ _ hu))

end DG.Derivatives
end FourTerm
