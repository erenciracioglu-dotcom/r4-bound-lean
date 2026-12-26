module

public import FourTermBound.DVWalls

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing
attribute [local irreducible] B P T rank
namespace DT
variable {p d m k C : ℕ} {w t δ : ℝ} {I : Box} {U : Fiber I d} {S : Setup p w U m k}
    {O : Outputs S} {M : Modular O} {f : Pt I.n → ℝ}


/-- DT (3) for all the affine functionals on the normalized ambient box. -/
def Strips (S : Setup p w U m k) : Prop :=
  ∀ (r : Vec I.n) (c : ℝ), (∑ i, |r i|) ≤ exp (B p^13) → (∃ i, 1 ≤ 2*(I.n:ℝ)*|r i|) →
    avg I.sites (fun i => indicator (S.active i ∧ |height r c (normalized I i)| ≤ eta (B p))) ≤
      S.μ * exp (-(B p^30)/2)

lemma indicator_nonneg (P : Prop) : 0 ≤ indicator P := by
  unfold indicator
  split <;> norm_num

lemma indicator_union {h : ℕ} (P : Prop) (T : Fin h → Prop) :
    indicator (P ∧ ∃ j, T j) ≤ ∑ j, indicator (P ∧ T j) := by
  by_cases hu : P ∧ ∃ j, T j
  · obtain ⟨j,hj⟩ := hu.2
    have he : indicator (P ∧ ∃ j, T j) = indicator (P ∧ T j) := by
      simp only [indicator,ite_eq_left hu,ite_eq_left (And.intro hu.1 hj)]
    rw [he]
    exact single_le_sum (f:=fun l => indicator (P ∧ T l)) (fun _ _ => indicator_nonneg _)
      (mem_univ j)
  simp only [indicator,ite_eq_right hu]
  exact sum_nonneg fun _ _ => indicator_nonneg _

def Walls.zone (A : Walls I.n (B p)) (S : Setup p w U m k) (i : Pt I.n) :=
  indicator (S.active i ∧ A.edge (normalized I i))

theorem Walls.zone_bound (A : Walls I.n (B p)) (hn : (I.n:ℝ) ≤ B p) (hs : Strips S) :
    avg I.sites (A.zone S) ≤ 2*B p * (S.μ * exp (-(B p^30)/2)) := by
  let G (j : Fin A.h) (i : Pt I.n) :=
    indicator (S.active i ∧ |height (A.row j) (A.c j) (normalized I i)| ≤ eta (B p))
  have hu : ∀ i ∈ I.sites, A.zone S i ≤ ∑ j, G j i :=
    fun i _ => indicator_union (S.active i) fun j =>
      |height (A.row j) (A.c j) (normalized I i)| ≤ eta (B p)
  apply (avg.mono hu).trans
  rw [← avg.commute_sum univ I.sites G]
  apply le_trans (sum_le_sum (s:=univ) fun j _ => hs (A.row j) (A.c j) (A.norm j) (A.live j))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hh : (A.h:ℝ) ≤ 2*(I.n:ℝ) := by exact_mod_cast A.size
  exact mul_le_mul_of_nonneg_right (by linarith only [hh,hn]) (mul_pos S.μ_pos (exp_pos _)).le

end DT
end FourTerm
