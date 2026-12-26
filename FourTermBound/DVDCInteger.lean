module

public import FourTermBound.DVDCCoreBox
public import FourTermBound.DVDCRays
public import FourTermBound.DVDCMargins

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DC
open DG DI.Sample
variable {I J : Box} {N q : ℕ} {c t ε : ℝ} {f : Pt J.n → ℝ}

variable {x y z : Residue J} {a b : ℕ} {μ : Residue J → ℝ}

def scaled (J : Box) (f : Pt J.n → ℝ) (x : Residue J) :=
  f (read J x) / avg J.sites f

def anchor (J : Box) := (project J (root0 J), project J (step0 J))

def errorAt (J : Box) (f : Pt J.n → ℝ) :=
  deviation (ray J 0) (ray J 1) (ray J 2) (ray J 3) (scaled J f)

lemma vanishes (hf : Sparse J f) {x d : Pt J.n} (hd : d ≠ 0)
    (hi : ∀ i : ℕ, i < 4 → x + i • d ∈ J.sites) :
    errorAt J f (project J x,project J d) = -1 := by
  have h0 : ∃ i : ℕ, i < 4 ∧ f (x+i • d) = 0 := by
    by_contra! hn
    exact hf.free x d hd (fun i h => ⟨hi i h,lt_of_le_of_ne
      (hf.bounds _ (hi i h)).1 (Ne.symm (hn i h))⟩)
  obtain ⟨i,hi',he⟩ := h0
  have hz : scaled J f (ray J i (project J x,project J d)) = 0 := by
    rw [scaled,ray_project,read_project (hi i hi'),he,zero_div]
  have ha : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rw [errorAt,deviation]
  rcases ha with rfl|rfl|rfl|rfl <;> simp only [hz,Complex.ofReal_zero,mul_zero,zero_mul,zero_sub]

lemma boundary (hj : Sides J N) (hl : ∀ i, 100 ≤ J.H i) (hf : Sparse J f)
    (x : Residue J × Residue J) (hx : x ∈ patch J) (y : Residue J × Residue J)
    (hy : y ∈ patch J) : errorAt J f (x-y+anchor J) = -1 := by
  obtain ⟨hx₁,hx₂⟩ := mem_product.mp hx
  obtain ⟨hy₁,hy₂⟩ := mem_product.mp hy
  have hd := nonconstant hj hl (core_member hx₂) (core_member hy₂)
  have hu (i : ℕ) (hi : i < 4) := within_box (J:=J)
    (core_member hx₁) (core_member hy₁) (core_member hx₂) (core_member hy₂) hi
  have hh := vanishes hf hd hu
  simp only [map_add,map_sub,project_read] at hh
  exact hh

/-- A sparse integer support rules out the two positive grid estimates
for the complete list of masks, at any sufficiently small error. -/
theorem obstruction (hj : Sides J N) (hl : ∀ i, 100 ≤ J.H i) (hf : Sparse J f)
    (hq : 0 < q) (he : Even q) (hc : 1 ≤ c)
    (hs : 416*excess c < floorMass) : ¬ Tests q c (scaled J f) := by
  intro ht
  exact hs.not_ge ((patch_mass hj).trans (ht.support hq he hc (independent hj)
    (dual J) (patch_present J) (anchor J) (boundary hj hl hf)))

end DC
end FourTerm
