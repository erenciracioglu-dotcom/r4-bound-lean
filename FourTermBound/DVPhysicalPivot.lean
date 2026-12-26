module

public import FourTermBound.DVBandChange
public import FourTermBound.DVBandPlane
public import FourTermBound.DVSpatialDensity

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


namespace Frame
variable (F : Frame p I) (J : Band b I.n) (L : Band b 32) (y : Vec I.n)

def unscaled : Plane I.n := ⟨F.root,F.A,F.tail⟩
lemma unscaled_det : F.unscaled.A.det ≠ 0 := F.narrow.det (exp_pos _)

lemma unscaled_image (x : Vec I.n) (e : Vec 32) :
    F.unscaled.image x e = F.atReal x e := by
  funext i
  simp only [Plane.image,Plane.root,unscaled,atReal,mat,Pi.add_apply]
  ring

lemma raw_solution (e : Vec 32) :
    F.unscaled.solve y (L.param e) = J.param ((F.onBands J L).solve y e) := by
  have hi := (F.onBands J L).restore (F.band_det J L) y e
  rw [F.mapped,← F.unscaled_image] at hi
  exact (congrArg (fun z => F.unscaled.solve z (L.param e)) hi.symm).trans
    (F.unscaled.undo F.unscaled_det _ _)

lemma jac_content : J.content * (F.onBands J L).jac = F.unscaled.jac := by
  change _ * |(stretch F.A J.width).det⁻¹| = |F.A.det⁻¹|
  rw [stretch,Matrix.det_mul,Matrix.det_diagonal,← Band.content,mul_inv,abs_mul,
    abs_of_pos (inv_pos.mpr J.content_pos),mul_left_comm,mul_inv_cancel₀ J.content_pos.ne',mul_one]

def allowed := L.region ∩ (F.unscaled.solve y ⁻¹' J.region)

lemma allowed_meas : MeasurableSet (F.allowed J L y) :=
  L.region_meas.inter ((F.unscaled.cont_solve y).measurable J.region_meas)

lemma allowed_mem (e : Vec 32) :
    L.param e ∈ F.allowed J L y ↔ UnitBox e ∧ UnitBox ((F.onBands J L).solve y e) := by
  rw [allowed,Set.mem_inter_iff,L.param_mem,Set.mem_preimage,F.raw_solution,J.param_mem]

theorem change_space {g : Vec 32 → ℝ} (hg : Measurable g)
    (hi : Integrable (fun e =>
      if UnitBox ((F.onBands J L).solve y e) then g (L.param e) else 0) (cubeLaw 32)) :
    Expected volume ((F.allowed J L y).indicator g)
      (L.content * ∫ e, if UnitBox ((F.onBands J L).solve y e) then g (L.param e)
        else 0 ∂cubeLaw 32) := by
  let G := (F.unscaled.solve y ⁻¹' J.region).indicator g
  have hm : Measurable G :=
    hg.indicator ((F.unscaled.cont_solve y).measurable J.region_meas)
  have he : (fun e => G (L.param e)) =
      (fun e => if UnitBox ((F.onBands J L).solve y e) then g (L.param e) else 0) := by
    funext e
    simp only [G,Set.indicator,Set.mem_preimage,F.raw_solution J L y e,J.param_mem]
  have hG : (F.allowed J L y).indicator g = L.region.indicator G := by
    funext e
    simp only [allowed,G,Set.indicator,Set.mem_inter_iff]
    by_cases hl : e ∈ L.region <;> simp [hl]
  rw [hG,← he]
  exact L.change_variables hm (he.symm ▸ hi)

end Frame
end DN
end FourTerm
