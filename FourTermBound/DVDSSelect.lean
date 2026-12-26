module

public import FourTermBound.DVDSForecast

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Local MeasureTheory DT CX
attribute [local irreducible] K E B P T rank
namespace DS

variable {p d m k C : ℕ} {w t δ : ℝ} {I : Box} {U : Fiber I d} {S : Setup p w U m k}
    {O : Outputs S} {M : Modular O} {f : Pt I.n → ℝ}

namespace Return
variable (R : Return O) (hV : Plane.Controlled p R.V) (e : Vec 32) (h : RealSize p O.a)

lemma pick {a : ℝ} {g : Vec 32 → ℝ} (ha : 0 < a) (hg : a < ∫ z, g z ∂cubeLaw 32) :
    ∃ z, UnitBox z ∧ a < g z := by
  by_contra! hx
  by_cases hi : Integrable g (cubeLaw 32)
  · have hb := integral_mono_ae hi (integrable_const a)
      (DR.ae_box.mono fun z hz => hx z hz)
    rw [integral_const,probReal_univ,one_smul] at hb
    exact hg.not_ge hb
  rw [integral_undef hi] at hg
  exact hg.not_ge ha.le

theorem select (M : Modular O) (h : RealSize p O.a)
    (hs : exp (-(B p^5))/4 ≤ R.score M h f) :
    ∃ z, UnitBox z ∧ threshold (B p) S.μ / 5 < forecast M f (R.probe M h z) := by
  unfold score at hs
  rw [le_div_iff₀ S.μ_pos] at hs
  have hp : 0 < threshold (B p) S.μ := mul_pos S.μ_pos (exp_pos _)
  apply pick (div_pos hp (by norm_num))
  apply lt_of_lt_of_le _ hs
  rw [threshold] at hp ⊢
  linarith only [hp]

theorem before (M : Modular O) (ht : U.W.mem S.b) (ha : Nonempty (DL.Axes O))
    (hV : Plane.Controlled p R.V) (hb : R.BoundedLeft) (h : RealSize p O.a)
    (hs : exp (-(B p^5))/4 ≤ R.score M h f) :
    BeforeAxes M f := by
  obtain ⟨z,hz,he⟩ := R.select M h hs
  refine ⟨ht,ha,R.raw hV z,fun h' => ⟨?_,⟨R.outerData hV z h' M hz hb⟩⟩⟩
  rw [R.probe_eq]
  exact he.le

end Return
end DS
end FourTerm
