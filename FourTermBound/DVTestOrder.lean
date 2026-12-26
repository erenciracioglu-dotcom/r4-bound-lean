module

public import FourTermBound.DVBandChange
public import FourTermBound.DVBandRead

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


open Filter
namespace Band
variable {b' : ℝ} (L : Band b' l)

lemma test_order {F G : Vec a → ℝ} (hf : Continuous F) (hg : Continuous G)
    (h : ∀ s : Set (Vec a), MeasurableSet s →
      Integrable (s.indicator F) ∧ Integrable (s.indicator G) ∧
      (∫ x, s.indicator F x) ≤ ∫ x, s.indicator G x) (y : Vec a) :
    F y ≤ G y := by
  by_contra! hh
  let s := {x | G x < F x}
  obtain ⟨hi,hj,hk⟩ := h s (isOpen_lt hg hf).measurableSet
  let D := fun x => max (F x-G x) 0
  have he : D = s.indicator F - s.indicator G := by
    funext x
    simp only [D,s,Pi.sub_apply,Set.indicator,Set.mem_ofPred_eq]
    split
    next hh => exact max_eq_left (sub_nonneg.mpr hh.le)
    next hh => rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt hh)),sub_self]
  have hp : 0 < ∫ x, D x := by
    apply integral_pos_of_integrable_nonneg_ne_zero (x:=y)
    · exact (hf.sub hg).max continuous_const
    · rw [he]
      exact hi.sub hj
    · exact fun x => le_max_right _ _
    exact (lt_max_of_lt_left (sub_pos.mpr hh)).ne'
  rw [he,integral_sub' hi hj] at hp
  exact hk.not_gt (sub_pos.mp hp)

def around (k : ℕ) (x : Vec l) := clip (1-k*Metric.infDist x L.region)
lemma around_cont (k : ℕ) : Continuous (L.around k) := by
  have h := (Metric.lipschitz_infDist_pt L.region).continuous
  unfold around clip
  fun_prop

lemma around_one (k : ℕ) {x} (hx : x ∈ L.region) : L.around k x = 1 := by
  rw [around,Metric.infDist_zero_of_mem hx,mul_zero,sub_zero,clip_one le_rfl]

lemma around_limit (x : Vec l) :
    Tendsto (fun k => L.around k x) atTop (nhds (L.region.indicator (fun _ => (1:ℝ)) x)) := by
  by_cases hx : x ∈ L.region
  · simp only [L.around_one _ hx,Set.indicator_of_mem hx]
    exact tendsto_const_nhds
  have ht := (L.region_closed.notMem_iff_infDist_pos L.region_present).mp hx
  obtain ⟨N,hN⟩ := exists_nat_gt (1/Metric.infDist x L.region)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop N] with k hk
  rw [Set.indicator_of_notMem hx,around,clip_zero]
  exact sub_nonpos.mpr ((div_le_iff₀ ht).mp (hN.le.trans (by exact_mod_cast hk)))

lemma around_lip (J : Band b l) (k : ℕ) :
    UnitLip (fun t => L.around k (J.param t)) ((k:ℝ)*2) := by
  intro x y _ _ r hr hh
  apply (clip_lip _ _).trans
  rw [sub_sub_sub_cancel_left,← mul_sub,abs_mul,Nat.abs_cast,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hd := (Metric.lipschitz_infDist_pt L.region).dist_le_mul (J.param y) (J.param x)
  rw [Real.dist_eq,NNReal.coe_one,one_mul] at hd
  apply hd.trans
  apply (dist_pi_le_iff (by positivity : 0 ≤ 2*r)).mpr
  intro i
  rw [Real.dist_eq,param,param,add_sub_add_left_eq_sub,← mul_sub,abs_mul,
    abs_of_pos (J.pos _),abs_sub_comm]
  exact mul_le_mul (J.hi _) (hh i) (abs_nonneg _) (by norm_num)

end Band
end DN
end FourTerm
