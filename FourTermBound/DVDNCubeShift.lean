module

public import FourTermBound.DVCubePoints
public import FourTermBound.DVCubeRule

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

namespace Chart
variable (A : Chart p w U)
variable {D j : ℕ} {X : Cubes.Data A.total j} {Ψ : A.Coeff → ℝ}

lemma prior_complex (call : Call p C δ w t I f U) (g : Inputs A → ℂ) :
    (A.prior call).capply g = cavg (A.seeds true) fun x => cavg (A.seeds false) fun y => g (x,y) := by
  apply Complex.ext
  · simp only [Rule.re,A.prior_apply,cavg.re]
  simp only [Rule.im,A.prior_apply,cavg.im]

lemma cube_hom (X : Cubes.Data A.total j) (s : Cubes.Face j) :
    DM.Cube.vertex (Cubes.hom X) s = A.homogeneous (Cubes.point X s) := by
  funext i
  cases i with
  | none => exact Cubes.hom_none _ _
  | some t => exact Cubes.hom_some _ _ _

lemma cube_valid (call : Call p C δ w t I f U) (hj : j ≤ 3)
    (hx : Cubes.In X A.box.sites) (hi : Cubes.Full X) :
    DM.Cube.Valid none (Cubes.hom X) (P p^6) := by
  apply Cubes.hom_valid hi
  · have hh : (j:ℝ) ≤ 3 := by exact_mod_cast hj
    linarith only [hh,(A.mixed_range call).base]
  intro s
  rw [A.cube_hom]
  exact A.size_point call (hx s)

def product (X : Cubes.Data A.total j) (g : Cubes.Face j → Pt I.n → ℂ) (u : Inputs A) :=
  ∏ s, g s (A.place u (Cubes.point X s))

theorem cube_shift (call : Call p C δ w t I f U) (hD : 0 < D) (hd : (D:ℝ) ≤ exp (P p^6))
    (hΨ : DM.Profile Ψ D (P p^6)) (hj : j ≤ 3) (hx : Cubes.In X A.box.sites)
    (hi : Cubes.Full X) {Z : A.Coeff} (hz : DM.Cube.Fixed Z (Cubes.hom X))
    (g : Cubes.Face j → Pt I.n → ℂ) (hg : ∀ s x, ‖g s x‖ ≤ 1) :
    ‖(A.prior call).capply (fun u => A.product X g u*Ψ (A.coefficients call u + Z)) -
      (A.prior call).capply (fun u => A.product X g u*Ψ (A.coefficients call u))‖ ≤
        exp (-(P p^12)) := by
  rw [A.prior_complex,A.prior_complex,cavg.comm,cavg.comm (A.seeds true) (A.seeds false)]
  apply cavg.dist (A.seeds_pos call false)
  intro Y _
  have h := (A.mixed_range call).cube_shift hD hd hΨ (A.cube_valid call hj hx hi) hz g hg 0 0 Y
  rw [← pow_mul] at h
  simp only [DM.observation,AddMonoidHom.zero_apply,add_zero,wave.zero,one_mul,A.cube_hom] at h
  simp only [product,← A.aligned]
  exact h

end Chart
end DN
end FourTerm
