module

public import FourTermBound.DVTableBudget

@[expose] public section

/-!
# The division of a coefficient table is cheap on every path with small shifts

Written by Claude (step C4 for `SampleContacts`). Astra's `Table.smooth_at`
and `Table.cheap` are stated for a path whose slopes lie in the ranges `V`
and a box with `Sides J N` (32 variables of length about `N`). Their proofs
use these two hypotheses only through the bound
`|motion P.1 y i| ≤ 32 * (V i * N)` on the sites of the box. Here the same
statements are proved from a bound of that form with any constant
`c₀ ≤ exp L`, so that they apply to the box of the kept variables of a
sample, whose columns have different ranges.
-/

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DI.Sample DN DN.Menu DN.Parts DQ
namespace DH
variable {I J : Box} {m n d k q M N D : ℕ} {b H r c : ℝ}
    {F : Test d k} {A : DI.Item} {P : DI.Sample.Path n m} {S : Progressions m}
    {U : Fin I.n → ℕ} {w : Pt n → ℝ}

variable {f l p : ℕ} {L B : ℝ} {S₀ : DK.Frame k}
    {G : Law d k} {W : Law f k}

open Signal.Selection
variable {K₀ : Vec d →ₗ[ℝ] Vec d} {T : Vec f →ₗ[ℝ] Vec d} {M₀ : DK.Frame f}
  {P : DI.Sample.Path n J.n} {g₀ : Orbit J.n d k} {H₀ : AddSubgroup (Vec k)}

variable {j : Fin J.n} {X : Line n f}

open Signal.Selection Smoothing
variable {V : Fin n → ℕ} {M : DK.Frame f}

namespace Table
variable (A : Table M X V N L)

/-- `Table.smooth_at` from a bound on the shifts of the path. -/
lemma smooth_range {P : DI.Sample.Path n J.n} {c₀ : ℝ} (hc : 0 ≤ c₀)
    (hcl : c₀ ≤ exp L)
    (hrange : ∀ y ∈ J.sites, ∀ i : Fin n, |(motion P.1 y i:ℝ)| ≤ c₀*((V i:ℝ)*N))
    (hn : (n:ℝ) ≤ L) :
    Slow J (22*L) ((realLine A.error).comp (motion P.1)) := by
  intro y hy i
  change |∑ l, A.error i l * (motion P.1 y l:ℝ)| ≤ _
  apply (abs_sum_le_sum_abs _ _).trans
  have he (l : Fin n) : |A.error i l * (motion P.1 y l:ℝ)| ≤ c₀*exp (20*L) := by
    rw [abs_mul,mul_comm]
    refine (mul_le_mul_of_nonneg_right (hrange y hy l) (abs_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (A.near i l) hc
  apply (sum_le_sum (s:=univ) (fun l _ => he l)).trans
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  have hl := add_one_le_exp L
  apply (mul_le_mul (by linarith only [hn,hl] : (n:ℝ) ≤ exp L)
    (mul_le_mul_of_nonneg_right hcl (exp_pos (20*L)).le)
    (mul_nonneg hc (exp_pos (20*L)).le) (exp_pos L).le).trans
  rw [← exp_add,← exp_add,exp_le_exp]
  exact le_of_eq (by ring)

/-- `Table.cheap` from a bound on the shifts of the path. -/
lemma cheap_range {P : DI.Sample.Path n J.n} {c₀ : ℝ} (hc : 0 ≤ c₀)
    (hcl : c₀ ≤ exp L)
    (hrange : ∀ y ∈ J.sites, ∀ i : Fin n, |(motion P.1 y i:ℝ)| ≤ c₀*((V i:ℝ)*N))
    (hn : (n:ℝ) ≤ L) (hf : (f:ℝ) ≤ L) (hg : M.good L)
    (he : L+(2*f*L+22*L) ≤ B) (hr : 4*f*L+f*(n*(7*L)) ≤ B) :
    Cluster.Cheap A.division J B P := by
  refine ⟨?_,(A.discrete_cost P hf hg).raise hr⟩
  intro y hy i
  exact (inv_bound hf hg (A.smooth_range hc hcl hrange hn y hy) i).trans (exp_monotone he)

end Table

end DH
end FourTerm
