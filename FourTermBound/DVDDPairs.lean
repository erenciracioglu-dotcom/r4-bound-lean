module

public import FourTermBound.DVDDEntry
public import FourTermBound.DVDDReduction

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing
namespace DD
variable {d k m n f q D N : ℕ} {b r L B : ℝ} {I J : Box} {u : Pt k}
  {x y : Vec d} {G : Law d 1} {T : Vec d → ℂ}

open DH DI.Sample
variable {X : Line J.n d} {Z : Pt J.n → ℝ} {φ : Vec d → ℂ}

variable {F : Bi (Twin J.n d)} {U : Submodule ℝ (Twin J.n d)} {C : ℝ}

variable {V : Submodule ℝ (Twin J.n d)} {P : Bi (Twin J.n d)} {s t : ℝ}
  {z w : Twin J.n d}

variable {c : Vec d} {a : Pt J.n} {p : Pt d}

variable {h u : Pt J.n} {v : Pt d} {M : ℕ}

variable {R : ℝ}

attribute [local irreducible] npowRec in
theorem pair_estimate (D : ℕ) : PairEstimate D := by
  intro J M b hb _ hs _ d G X c Z φ hd _ hz hφ hh P hp
  have hy : 1 ≤ b := by linarith only [hb]
  have hr : 100 ≤ b^292 := hb.trans (le_self_pow₀ hy (by decide))
  have ha : 100*b^292 ≤ b^300 := DG.power_room hb (by decide)
  have he : 101*b^292 ≤ b^299 := by
    linarith only [DG.power_room hb (by decide : 292 < 293),
      DG.power_room hb (by decide : 293 < 299),hr]
  have h₀ : exp (-(b^292)) ≤ ‖observed J φ G X c Z‖ :=
    (exp_monotone (neg_le_neg (pow_le_pow_right₀ hy (by decide : 291 ≤ 292)))).trans hh
  have hd' := hd.trans (pow_le_pow_right₀ hy (by decide : 290 ≤ 292))
  intro x y p r s t hs' ht h₁ h₂ hx hy'
  obtain ⟨a,hu⟩ := length_exists hr hs' (h₁.trans (exp_monotone (neg_le_neg ha)))
  obtain ⟨v,hv⟩ := length_exists hr ht (h₂.trans (exp_monotone (neg_le_neg ha)))
  rcases le_total a v with hl|hl
  · exact ordered_entry hp hz hφ hr hd' hs.dim h₀ he hs' ht hx hy' hu hv hl
  rw [hp.symm (lattice x p) (lattice y r)]
  simp_rw [mul_right_comm (exp (b^299)) s t]
  exact ordered_entry hp hz hφ hr hd' hs.dim h₀ he ht hs' hy' hx hv hu hl

theorem Geometry.factor (hg : Geometry D) : Factorization D :=
  (hg.scales (pair_estimate D)).factor

end DD
end FourTerm
