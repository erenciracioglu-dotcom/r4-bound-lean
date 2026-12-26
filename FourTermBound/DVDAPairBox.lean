module

public import FourTermBound.DVDADiagonal
public import FourTermBound.DVDADisplace
public import FourTermBound.DVDAMixedFound
public import FourTermBound.DVDAStrength
public import FourTermBound.DVDAInteger

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Matrix
namespace DG.Progression
open Mesh
variable {d n : ℕ} {I : Box} {b r s : ℝ}
  {V : Matrix (Fin d) (Fin I.n) ℤ} {M : Fin d → ℕ} {u v : Pt d}
  {p q : Pt (d+I.n)} {x y c : Pt I.n} {Y : Table (d+I.n)} {ω : Vec (d+I.n)}

attribute [local irreducible] npowRec

open scoped ComplexConjugate
open Skew
variable {W : Padded I → ℝ} {h ξ : Padded I} {a₁ a₂ : Pt d → ℂ}
  {R : Matrix (Fin d) (Fin I.n) ℤ}

open Derivatives
variable {p₀ : Padded I × Padded I} {z : Padded I} {η : Pt d → ℂ}

open Model
open scoped Pointwise
attribute [local instance 2100] classicalPad

variable {A : Finset (Padded I × Padded I)}

theorem Strong.from_joint (hs : Strong I V M b) (hw : ∀ x, |W x| ≤ 1)
    (hc : Core (pairing I) (fun x => W x) (b^40) A)
    (hp : ∀ w ∈ box M 1, joint I V R w ∈ 2 • A - 2 • A) :
    Found I b W := by
  obtain ⟨p₀,hh⟩ := hc.displace hp
  have hf (x) : ‖(W x:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact hw x
  obtain ⟨η,hη,z,hz⟩ := pick (pairing I) hf (direction I V) hh
  rw [diagonal] at hz
  exact hs.mixed_found hw (crossForm I V R) (first_cap hw) (second_cap hη)
    ((mul_le_mul_of_nonneg_right (shift_cost hs.large) (sq_nonneg _)).trans hz)

end DG.Progression
end FourTerm
