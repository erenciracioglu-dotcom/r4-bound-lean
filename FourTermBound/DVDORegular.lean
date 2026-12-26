module

public import FourTermBound.DVDOEntry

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

open Cubes Cubes.Count FiberSum.LinearMesh
variable {j : ℕ}

open Matrix FiberSum FiberSum.Split DM
variable {D : Products p A.a (DS.rest p A.a)} {hj : j ≤ 3} {X : Table A.total j}

lemma raw_pivot (call : Call p C δ w t I f U) (hj : j ≤ 3)
    (hx : In (rows X) A.box.sites) :
    ((left (A.pivotSlots hj) (affine X)).det.natAbs:ℝ) ≤ exp (56*P p) := by
  rw [A.left_det,← Int.cast_natCast,← Int.abs_eq_natAbs,Int.cast_abs,Int.cast_det]
  apply FiberSum.small_det (by linarith only [call.high_P])
    (by rw [Fintype.card_fin]; omega)
  intro r k
  change |(X (A.extra (Layout.minor hj k)) (some r):ℝ)| ≤ _
  rw [time_eq,← A.extra_side (Layout.minor hj k)]
  exact A.vertex_size hx _ _

lemma mesh_margin (call : Call p C δ w t I f U) (i : Fin I.n) (r : Var A.total) :
    exp (56*P p) ≤ sigma p*A.mesh i r := by
  have he : E p ≤ P p :=
    (le_self_pow₀ (by linarith only [dm_long call.forecast.large]) (by decide : (2:ℕ) ≠ 0)).trans
      call.late.size.1
  apply le_trans _ (mul_le_mul_of_nonneg_left (A.mesh_large call i r) (show 0 ≤ sigma p from (exp_pos _).le))
  rw [sigma,← exp_add,exp_le_exp]
  have ht := power_step (by linarith only [call.high_P] : 100 ≤ P p) (by decide : 1 < 12)
  rw [pow_one] at ht
  linarith only [he,ht,call.high_P]

lemma regular (hb : B p ≤ b) (hx : In (rows X) A.box.sites)
    (h : (A.layout D hj).Good hj b X) (i : Fin I.n) :
    Minor (Split.core (A.pivotSlots hj) (affine X) (A.mesh i) (I.H i)) (2*b^11) := by
  have hu : 1 ≤ b := by linarith only [A.big,hb]
  refine ⟨by linarith only [one_le_pow₀ hu (n:=11)],?_,?_,?_⟩
  · change Fintype.card (Option (Fin j)) ≤ 7
    rw [Fintype.card_option,Fintype.card_fin]
    omega
  · intro r k
    exact A.entries_cap hx i r (A.pivotSlots hj k) hb
  rw [A.core_det,abs_div,abs_of_pos (pow_pos (time_pos _) _),
    le_div_iff₀ (pow_pos (time_pos _) _)]
  have hd : b^4 ≤ 2*b^11 := by
    linarith only [pow_le_pow_right₀ hu (by decide : 4 ≤ 11),one_le_pow₀ hu (n:=11)]
  apply (mul_le_mul_of_nonneg_right (exp_monotone (neg_le_neg hd))
    (pow_pos (time_pos _) _).le).trans
  exact h.1

theorem prepared (call : Call p C δ w t I f U) (hb : B p ≤ b) (hx : In (rows X) A.box.sites)
    (h : (A.layout D hj).Good hj b X) (i : Fin I.n) :
    Split.Ready (A.pivotSlots hj) (affine X) (A.mesh i) (A.rowWeights i) (I.H i) (2*b^11) (sigma p) := by
  refine ⟨by exact_mod_cast I.pos i,A.row_samples call hb i,A.regular hb hx h i,
    fun r k => A.entries_cap hx i r (incl (A.pivotSlots hj) k) hb,(exp_pos _).le,?_,?_⟩
  · rw [sigma,exp_le_one_iff]
    linarith only [(E_size A.big).1,A.big]
  exact fun k => (A.raw_pivot call hj hx).trans (A.mesh_margin call i _)

end Chart
end DN
end FourTerm
