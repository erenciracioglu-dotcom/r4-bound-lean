module

public import FourTermBound.DVPricedError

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

namespace LiftLaw
open DP
open scoped ComplexConjugate
variable {r s : ℝ} {τ : Pt I.n → ℂ}

variable {g g₁ g₂ : Pt I.n → ℂ} {l₁ l₂ : ℝ}

namespace ScalarWeight
variable {K K₀ K₁ K₂ : Pt I.n → ℂ} {ε : ℝ}

namespace Within

lemma quadrature {ι : Type} (Q : Rule ι) {v : ι → ℝ} {g : ι → Pt I.n → ℝ}
    (hv : ∀ i, 0 ≤ v i) (hs : 0 ≤ s) (he : 0 ≤ ε) (hc : Q.apply v ≤ l₁)
    (h : ∀ i, Within A r s ε (fun x => (g i x:ℂ))) :
    Within A r (l₁*s) (l₁*ε) (fun x => ↑(Q.apply fun i => v i * g i x)) := by
  let c (i : ι) : ℂ := (Q.weight i:ℂ) * (v i:ℂ)
  have hz : ∑ i ∈ Q.nodes, ‖c i‖ ≤ l₁ := by
    apply le_trans _ hc
    apply sum_le_sum
    intro i hi
    unfold c
    rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_eq_abs,abs_of_nonneg (hv i),abs_of_nonneg (Q.pos i hi)]
  have hx := total Q.nodes (c:=fun i => ‖c i‖*s) (e:=fun i => ‖c i‖*ε)
    (K:=fun i x => c i*(g i x:ℂ)) (fun i => (h i).scale (c i))
  rw [← sum_mul,← sum_mul] at hx
  have ht := hx.raise le_rfl (mul_le_mul_of_nonneg_right hz hs)
    (mul_le_mul_of_nonneg_right hz he)
  simpa only [c,mul_assoc,Rule.apply,Complex.ofReal_sum,Complex.ofReal_mul] using ht

end Within
end ScalarWeight
end LiftLaw
end DN
end FourTerm
