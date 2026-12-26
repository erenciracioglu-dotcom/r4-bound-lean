module

public import FourTermBound.DVDeckUnique
public import FourTermBound.DVDeckProjection

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace FiberSum.Split
open Matrix MeasureTheory Cover
open scoped ENNReal
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] {e e' : α ↪ ι} {R : Matrix α ι ℤ}
  {g g' : (α → ℝ) → ℝ} {f : (ι → ℝ) → ℝ}

def divideAt (e : α ↪ ι) (f : (ι → ℝ) → ℝ) (v : α → ℝ) (t : Free e → ℝ) := f (unsplit e (v,t))

def picked (e : α ↪ ι) (R : Matrix α ι ℤ) (f : (ι → ℝ) → ℝ) :=
  value (left e R) (right e R) (divideAt e f)

omit [DecidableEq α] [Fintype ι] in
lemma divide_compact (e : α ↪ ι) (hk : HasCompactSupport f) :
    HasCompactSupport (Function.uncurry (divideAt e f)) := by
  let r := fun x : ι → ℝ => (x ∘ e,x ∘ incl e)
  have hc : Continuous r := by unfold r; fun_prop
  apply HasCompactSupport.of_support_subset_isCompact (hk.isCompact.image hc)
  rintro ⟨v,t⟩ ht
  refine ⟨unsplit e (v,t),subset_tsupport _ ht,Prod.ext ?_ ?_⟩
  · exact funext fun i => unsplit_left e v t i
  exact funext fun i => unsplit_right e v t i

omit [DecidableEq α] [Fintype ι] in
lemma divide_cont (e : α ↪ ι) (hc : Continuous f) :
    Continuous (Function.uncurry (divideAt e f)) :=
  hc.comp (unsplit_cont e)

theorem picked_test (h : (left e R).det ≠ 0) (hc : Continuous f) (hk : HasCompactSupport f)
    (hn : ∀ x, 0 ≤ f x) {H : (α → ℝ) → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ y, ENNReal.ofReal (picked e R f y) * H y) =
      ∫⁻ x, ENNReal.ofReal (f x) * H ((real R).mulVec x) := by
  have ha := divide_cont e hc
  simp_rw [picked,value_ofReal h _ ha (divide_compact _ hk) (fun _ _ => hn _)]
  have hb := (ENNReal.continuous_ofReal.comp ha).measurable
  rw [Cover.test h _ (F:=fun v t => ENNReal.ofReal (divideAt e f v t)) hb hH]
  have hm : Continuous (real R).mulVec := continuous_const.matrix_mulVec continuous_id
  have hg := (ENNReal.continuous_ofReal.comp hc).measurable.mul (hH.comp hm.measurable)
  refine Eq.trans ?_ ((preserves e).lintegral_comp hg)
  apply lintegral_congr
  rintro ⟨v,t⟩
  simp only [mul_real]
  rfl

theorem switch_pivot (h : (left e R).det ≠ 0) (h' : (left e' R).det ≠ 0)
    (hc : Continuous f) (hk : HasCompactSupport f) (hn : ∀ x, 0 ≤ f x) :
    picked e R f = picked e' R f := by
  apply eq_density
    (value_cont _ _ (divide_cont e hc) (divide_compact e hk))
    (value_cont _ _ (divide_cont e' hc) (divide_compact e' hk))
    (value_nonneg _ _ (fun _ _ => hn _)) (value_nonneg _ _ (fun _ _ => hn _))
  exact fun _ hH => (picked_test h hc hk hn hH).trans (picked_test h' hc hk hn hH).symm

end FiberSum.Split
end FourTerm
