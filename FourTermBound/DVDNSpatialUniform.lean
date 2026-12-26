module

public import FourTermBound.DVDNLiftSeed
public import FourTermBound.DVDNNoiseCost
public import FourTermBound.DVLawMotion

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DN
variable {p d C : ℕ} {w t c δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

variable {n a l m : ℕ} {b : ℝ}

open DT

variable {A : Chart p w U}

namespace Chart
variable (A : Chart p w U) {q : ℕ}

theorem all_escape (call : Call p C δ w t I f U)
    (hq : q ≤ T p) (v : Seed A) (hv : ∀ i j, 0 ≤ v i j ∧ v i j ≤ q) :
    (A.prior call).prob (fun u => A.trans v u ∉ (A.prior call).nodes) ≤ 1/(2*(T p:ℝ)) := by
  apply (Rule.union_bound (s:=univ (α:=Fin I.n × Option (Fin A.total)))
    (fun ij => A.leaves v ij.1 ij.2) (by
      intro u hu he
      by_contra hn
      apply he
      have hy := (mem_product.mp hu).2
      refine mem_product.mpr ⟨?_,hy⟩
      apply (avg.mem_rectangle (S:=A.choices true)).mpr
      intro i j
      by_contra hx
      exact hn ⟨(i,j),mem_univ _,hx⟩)).trans
  apply (sum_le_sum fun ij _ => A.one_escape call v ij.1 ij.2 (hv _ _).1 (hv _ _).2).trans
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_option,Fintype.card_fin,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  exact noise_price A call hq

theorem spatial_uniform (call : Call p C δ w t I f U)
    [NeZero q] (hq : q ≤ T p) :
    DQ.Random.Close (A.prior call) (A.residue q) (1/(2*(T p:ℝ))) := by
  apply Rule.shifted
  intro V R
  have hh := (A.prior call).move_cost _ (A.trans_inj (A.shift V)) (fun _ _ _ => le_rfl)
    (A.all_escape call hq (A.shift V) (A.shifts V)) (fun u => R (A.residue q u))
  simp only [A.shifted] at hh
  exact hh

end Chart
end DN
end FourTerm
