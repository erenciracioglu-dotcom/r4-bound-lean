module

public import FourTermBound.DVPhysicalBand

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
variable (F : Frame p I) (J : Band b I.n) (L : Band b 32)

def onBands : Plane I.n where
  base i := F.root i + (F.A.mulVec J.left i + ∑ j, F.tail i j * L.left j)
  A := stretch F.A J.width
  extra i j := F.tail i j * L.width j

theorem mapped (s : Vec I.n) (e : Vec 32) :
    (F.onBands J L).image s e = F.atReal (J.param s) (L.param e) := by
  funext i
  simp only [Plane.image,Plane.root,onBands,Pi.add_apply,atReal,Band.param,
    stretch,Matrix.mul_diagonal,mat,Matrix.mulVec,dotProduct,mul_add,sum_add_distrib,← mul_assoc]
  ring

theorem in_space {s : Vec I.n} {e : Vec 32} (hs : UnitBox s) (he : UnitBox e) (i : Fin I.n) :
    0 < (F.onBands J L).image s e i ∧ (F.onBands J L).image s e i < 1 := by
  rw [F.mapped J L]
  have ht : 0 < tau (B p) := exp_pos _
  have hr : |(0:ℝ)| ≤ tau (B p)/25 := by rw [abs_zero];positivity
  simpa only [add_zero,atReal,root] using F.narrow.inside ht i (F.tail_le i) (J.range hs)
    (L.range he) (F.hx i) (F.hz i) hr

lemma band_det : (F.onBands J L).A.det ≠ 0 := F.narrow.stretch_det (exp_pos _) J.pos

lemma band_small (i j : Fin I.n) : |(F.onBands J L).A i j| ≤ 2 :=
  F.narrow.stretch_small (exp_pos _) (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
    J.pos J.hi i j

theorem band_row (hp : 100 ≤ B p) (hb : B p ≤ b) (i : Fin I.n) :
    ∑ j, |(F.onBands J L).A⁻¹ i j| ≤ exp (b^11) := by
  simp only [onBands,stretch_inv J.pos,Matrix.diagonal_mul,abs_mul,abs_of_pos (inv_pos.mpr (J.pos _))]
  rw [← mul_sum]
  have hi := inv_anti₀ (exp_pos _) (J.lo i)
  rw [exp_neg,inv_inv] at hi
  have he : tau b ≤ tau (B p) :=
    exp_monotone (neg_le_neg (pow_le_pow_left₀ (by linarith only [hp]) hb 10))
  have hx := (F.narrow.inverse (exp_pos _) i).trans
    (div_le_div_of_nonneg_left (by norm_num) (exp_pos _) he)
  exact (mul_le_mul hi hx (sum_nonneg fun _ _ => abs_nonneg _) (exp_pos _).le).trans
    (inv_cost (hp.trans hb))

theorem band_jac (hp : 100 ≤ B p) (hb : B p ≤ b) (hn : (I.n:ℝ) ≤ b) :
    (F.onBands J L).jac ≤ exp (b^13) := by
  rw [Plane.jac,← Ring.inverse_eq_inv,← Matrix.det_nonsing_inv]
  exact (det_bound (exp_pos _).le (F.band_row J L hp hb)).trans (jac_cost (hp.trans hb) hn)

end Frame
end DN
end FourTerm
