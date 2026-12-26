module

public import FourTermBound.DVBranchPrice
public import FourTermBound.DVForecastApprox
public import FourTermBound.DVPriceRule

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

open MeasureTheory CX
variable {q : ℕ}

open DS


open LiftLaw
namespace Segment
variable {J : Segment A b} {R : Drawn A} (h : RealSize p A.a)

open Cubes Cubes.Count
variable (x : Pt I.n) (u : Pt A.small.n) (v : Pt A.large.n)

open LiftLaw.ScalarWeight
variable (call : Call p C δ w t I f U) {r : ℝ}
    {V : Progressions A.total} {W : Table I.n 0 → ℂ}

variable {a₁ a₂ c₁ c₂ t₀ : ℝ} {l₁ l₂ l₃ : ℕ}

variable {x' y' : Pt I.n}

namespace Smooth
variable (S : J.Smooth R (b^3))

variable (G : DQ.Branch (J.raw R)) (e : Assign A 0 (modulusOf J R G))

include call in
theorem represented (hm : exp (-(b^6)) ≤ A.μ) (hd : DualBounds A (b^14)) :
    Within A (b^1000) (exp (b^1000)) (exp (-(b^100))) (fun x => (S.value h x:ℂ)) := by
  have hl := A.big.trans J.room
  have ht := Within.quadrature (A:=A) S.table.Q (v:=fun i => (S.table.branch i).mass)
    (g:=fun i => S.part h (S.table.branch i)) (fun i => (S.table.branch i).mass_pos.le)
    (exp_pos _).le (exp_pos _).le S.table.cost
    (fun i => S.part_price h call (S.table.branch i) (S.table.size i) hm hd)
  simp_rw [S.all_parts h]
  exact ht.raise le_rfl (two_cost hl (by decide) (by decide)) (DP.pay hl (by decide) (by decide))

end Smooth

include call in
theorem scalar_approx (J : Segment A b) (R : Drawn A) (hg : R.Good)
    (hE : b^3 ≤ E p) (hm : exp (-(b^6)) ≤ A.μ) (hd : DualBounds A (b^14)) :
    Approx A b (fun x => (J.weight R h x:ℂ)) := by
  have hl := A.big.trans J.room
  have h₁ : 1 ≤ b := by linarith only [hl]
  obtain ⟨hc,S,hs⟩ := J.approximate R h call hg (le_self_pow₀ h₁ (by decide)) hE hm
  refine ⟨?_,?_⟩
  · intro x _
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (hc x).trans (increase hl (by decide))
  obtain ⟨u,hu,hv⟩ := S.represented h call hm hd
  refine ⟨u,hu,?_⟩
  have hc' := avg.bound I.present hv
  rw [← pow_mul] at hs
  apply le_trans _ ((add_le_add hs hc').trans (DP.sum_errors hl (by decide) (by decide)))
  rw [← avg.add]
  apply avg.mono
  intro x _
  have ht := norm_sub_le_norm_sub_add_norm_sub (J.weight R h x:ℂ) (S.value h x:ℂ) (u x)
  rwa [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at ht

end Segment
end DN
end FourTerm
