module

public import FourTermBound.DVCXCramer

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace CX
variable {m n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {G : ι → Fin m → Vec m → ℝ} {p : Fin m → Vec m → ℝ} {z u : ℝ}

/-- The regularizing parameter z is strictly positive. All coefficients
use the same denominator. -/
structure Projection (G : ι → Fin m → Vec m → ℝ) (p : Fin m → Vec m → ℝ) (z : ℝ) where
  d : Vec m → ℝ
  b : ι → Vec m → ℝ
  dpoly : LinePoly d (Fintype.card ι*2)
  bpoly : ∀ j, LinePoly (b j) (Fintype.card ι*2)
  dpos : ∀ x, 0 < d x
  reg : 0 < z
  affine : ∀ j k, LinePoly (G j k) 1
  target : ∀ k, LinePoly (p k) 1
  system : ∀ i x, (∑ j, gram z G x i j * (b j x / d x)) = ∑ k, G i k x * p k x

theorem projection_exists (hg : ∀ j k, LinePoly (G j k) 1)
    (hp : ∀ k, LinePoly (p k) 1) (hz : 0 < z) : Nonempty (Projection G p z) := by
  let d (x : Vec m) (j : ι) := ∑ k, G j k x * p k x
  have hd (j : ι) : LinePoly (fun x => d x j) 2 :=
    LinePoly.sum fun k => (hg j k).mul (hp k)
  have ha (i j : ι) : LinePoly (fun x => gram z G x i j) 2 :=
    (LinePoly.const _).add (LinePoly.sum fun k => (hg i k).mul (hg j k))
  exact ⟨⟨fun x => (gram z G x).det,fun j x => (gram z G x).cramer (d x) j,
    det_line ha,cramer_line ha hd,gram_pos hz G,hz,hg,hp,
    fun i x => solve_det _ _ (gram_pos hz G x).ne' i⟩⟩

end CX
end FourTerm
