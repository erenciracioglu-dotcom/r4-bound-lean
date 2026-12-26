module

public import FourTermBound.DVXNine

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open scoped ComplexConjugate
open Grid Matrix
namespace DX
open DG DG.Pairing DC
variable {J : Box} {b : ℝ}

/-- Anchors for one cell. For a bounded real function `I` and a level `τ`
there is a list of at most `2/τ^2` pairs (translation, character) such
that every pair whose coefficient against the cell has size at least `τ`
differs from a listed pair by a step `l` of the cell, with the angles of
the difference of the characters close to integers on the scale of the
sides of the cell: the bound (9). -/
theorem cell_anchors (A : Cell J b) {I : Residue J → ℝ} (hI : ∀ y, |I y| ≤ 1)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ L : Finset (Residue J × Residue J), (L.card:ℝ) * τ^2 ≤ 2 ∧
      ∀ h ξ : Residue J, τ ≤ ‖(dual J).coeff (fun x => A.value x * (I (x+h):ℂ)) ξ‖ →
        ∃ a ∈ L, ∃ l ∈ Progression.box A.m 2, step J A.V l = h - a.1 ∧
          ∃ r : Fin A.d → ℝ, (∀ j, 1 ≤ r j) ∧
            (∀ j, |residual (rowAngle J A.V (ξ - a.2) j + bend A.Q l j)| *
              (2 * (A.m j:ℝ) + 1) ≤ r j / 2) ∧
            τ^2/2 * ∏ j, r j ≤ 1 := by
  obtain ⟨L,-,hcard,hcov⟩ := anchors (fun y => (I y:ℂ)) A.vec
    (univ.filter fun p : Residue J × Residue J =>
      τ ≤ ‖(dual J).coeff (fun x => A.value x * (I (x+p.1):ℂ)) p.2‖) hτ (real_mass hI)
    (fun p _ => A.vec_mass p)
    (fun p hp => by
      have h : τ ≤ ‖(dual J).coeff (fun x => A.value x * (I (x+p.1):ℂ)) p.2‖ :=
        (mem_filter.mp hp).2
      have e := A.vec_ip I p.1 p.2
      show τ ≤ ‖ip (fun y => (I y:ℂ)) (A.vec (p.1,p.2))‖
      rw [e]
      exact h)
  refine ⟨L,hcard,fun h ξ hh => ?_⟩
  obtain ⟨a,ha,hip⟩ := hcov (h,ξ) (mem_filter.mpr ⟨mem_univ _,hh⟩)
  have hip' : τ^2/2 ≤ ‖ip (A.vec (h,ξ)) (A.vec (a.1,a.2))‖ := hip
  obtain ⟨l,hl,hstep,hprod⟩ := anchor_overlap A h ξ a.1 a.2 (half_pos (pow_pos hτ 2)) hip'
  obtain ⟨r,h1,h2,h3⟩ := nine A (ξ - a.2) l (half_pos (pow_pos hτ 2)) hprod
  exact ⟨a,ha,l,hl,hstep,r,h1,h2,h3⟩

end DX
end FourTerm
