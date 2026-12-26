module

public import FourTermBound.DVDAHalf
public import FourTermBound.DVDAExtract
public import FourTermBound.DVDABands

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

open Skew
variable {a b' c' : Pt d → ℂ}

variable {H : Type} [AddCommGroup H] [Fintype H]
  {φ : Pt d →+ H} {t : ℝ}

/-- Finite Fourier extraction for an ordinary bilinear phase on a symmetric integer box. -/
theorem extract (C : Pairing H) (m : Bilin (Pt d))
    (hu : Set.InjOn φ (box M 2)) (ha : UnitOn (box M 1) a)
    (hb : UnitOn (box M 1) b') (hc : ∀ x, ‖c' x‖ ≤ 1)
    (hs : ∀ x, c' x ≠ 0 → x ∈ box M 2)
    (ht : 0 ≤ t) (hh : t*((box M 1).card:ℝ)^2 ≤ ‖mixed m (box M 1) a b' c'‖) :
    ∃ ξ, t^3*((box M 1).card:ℝ) ≤ ((3:ℝ)^d)^3*‖Skew.coeff C φ (box M 2) (raised m c') ξ‖ := by
  have hd : Domain (box M 1) (box M 3) (raised m c') := by
    apply domain
    intro x hx
    exact hs x (fun he => hx (by rw [raised,he,zero_mul]))
  rw [shape] at hh
  exact Skew.extract C (Skew.form m) hd (absorb_cap m ha) (absorb_cap m hb)
    (raise_cap m hc) hu (box_mono (by norm_num)) ⟨0,has_zero _ zero_le_one⟩
    (fun _ hx _ hy => double_box hx hy) ht hh (triple_count M)

end DG.Progression
end FourTerm
