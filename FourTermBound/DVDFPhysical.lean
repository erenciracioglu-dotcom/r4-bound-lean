module

public import FourTermBound.DVDFBudget
public import FourTermBound.DVDEClass

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing DE.Branch
namespace DF
variable {I J : Box} {n m d k N D q : ℕ} {a b c u : ℝ}
  {V : Progressions I.n} {o p : Pt I.n} {F : Test d k} {g : Orbit I.n d k}

open DI DI.Sample
attribute [local irreducible] npowRec


/-- A consecutive physical cell at which the reference density is to be evaluated. -/
structure Physical (I : Box) (b : ℝ) (V : Progressions I.n) : Prop where
  unit : V.step = 1
  sub : V.support ⊆ I.sites
  length : ∀ i, (I.H i:ℝ) * exp (-(refScale b^10)) ≤ V.len i

variable {U : Fin I.n → ℕ} {W : Progressions I.n}

lemma Physical.setting (h : Physical I b V) (hr : Ranges I J N U b)
    (hl : b^5000000 ≤ log N) : Setting V.box (refScale b) := by
  have hb := hr.large
  refine ⟨base hb,hr.dim_bound.trans (data_scale hb),?_⟩
  intro i
  have hp : (0:ℝ) < V.len i := by exact_mod_cast V.nonempty i
  have hq : (0:ℝ) < I.H i := by exact_mod_cast I.pos i
  change refScale b^35 ≤ log (V.len i)
  apply le_trans _ (log_le_log (by positivity) (h.length i))
  rw [log_mul hq.ne' (exp_pos _).ne',log_exp]
  linarith only [side_room hb,hr.old i,hl,large_log hr,hb]

def lift (V W : Progressions n) : Progressions n := { W with base := V.point W.base }

lemma lift_point {V W : Progressions n} (hv : V.step = 1) (x : Pt n) :
    (lift V W).point x = V.point (W.point x) := by
  ext i
  simp [Progressions.point,lift,hv,add_assoc]

lemma lift_image {V W : Progressions n} (hv : V.step = 1) :
    (lift V W).support = W.support.image V.point := by
  rw [← W.image_point,← (lift V W).image_point,image_image]
  exact image_congr fun x _ => lift_point hv x

lemma Physical.slice (h : Physical I b V) (hb : 100 ≤ b)
    (hw : Slice (2*refScale b^34) V.box W) :
    Slice (scalarCost b^15) I (lift V W) := by
  have hp := base hb
  refine ⟨?_,hw.step.trans (exp_monotone ?_),?_⟩
  · rw [lift_image h.unit]
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    apply h.sub
    rw [← V.image_point]
    exact mem_image_of_mem _ (hw.subset hz)
  · linarith only [box_room hb,hp,basic hp (by decide : 0 < 10)]
  intro i
  apply le_trans _ (hw.length i)
  apply le_trans _ (mul_le_mul_of_nonneg_right (h.length i) (exp_pos _).le)
  rw [mul_assoc,← exp_add]
  exact mul_le_mul_of_nonneg_left
    (exp_monotone (by linarith only [box_room hb])) (Nat.cast_nonneg _)

lemma lift_mean {V W : Progressions n} (hv : V.step = 1) (f : Pt n → ℝ) :
    avg (lift V W).support f = avg W.support (fun z => f (V.point z)) := by
  rw [lift_image hv,avg,avg,card_image_of_injective _ V.inj_point,sum_image V.inj_point.injOn]

end DF
end FourTerm
