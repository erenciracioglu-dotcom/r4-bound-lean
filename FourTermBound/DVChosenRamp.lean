module

public import FourTermBound.DVForecastTable
public import FourTermBound.DVSoftPush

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


open LiftLaw
namespace Segment
variable (J : Segment A b) (R : Drawn A) (h : RealSize p A.a)

variable (call : Call p C δ w t I f U) (hg : R.Good)
    (x : Pt I.n) (u : Pt A.small.n) (v : Pt A.large.n)

variable {z : ℝ}

include call hg in
theorem chosen_ramp (hz : b ≤ z) (he : z ≤ E p) :
    ∃ Z : J.Smooth R z, ∀ D : Vec I.n → ℝ, Continuous D → (∀ y, |D y| ≤ 1) →
      |(∫ y, Z.spatial y * D y ∂cubeLaw I.n) -
        ∫ e, ∫ s, D ((J.plane R).image s e) ∂cubeLaw I.n ∂cubeLaw 32| ≤ exp (-(z^29)) := by
  have hl := A.big.trans J.room
  have hu := hl.trans hz
  have hd := call.dimension.trans (J.room.trans hz)
  have hp := (J.safe R call).raise (by linarith only [hl]) hz
  obtain ⟨H⟩ := DQ.System.plan (J.suitable R call hg) A.big J.room
  have hv : ∀ j, exp (z^30) ≤ I.H j := by
    intro j
    rw [← le_log_iff_exp_le (by exact_mod_cast I.pos j)]
    have ht : E p ≤ P p :=
      (le_self_pow₀ (by linarith only [hu,he] : 1 ≤ E p) (by decide : (2:ℕ) ≠ 0)).trans
        call.late.size.1
    exact (pow_le_pow_left₀ (by linarith only [hu]) (he.trans ht) 30).trans (call.log_side j).le
  refine ⟨⟨hz,⟨hp.soft hu hd,hp.soft_cap hu hd,hp.soft_lip hu hd⟩,
    Plane.AtBudget.soft_close (I:=I) hp hu hd hv,H.trim hl hz⟩,?_⟩
  intro D hD hc
  have hi : ∀ s e, UnitBox s → UnitBox e → UnitBox ((J.plane R).image s e) := by
    intro s e hs he i
    obtain ⟨h₁,h₂⟩ := R.R.frame.in_space J.primary J.extra hs he i
    exact ⟨h₁.le,h₂.le⟩
  exact Plane.AtBudget.soft_push D hD hc hp hu hd hi

end Segment
end DN
end FourTerm
