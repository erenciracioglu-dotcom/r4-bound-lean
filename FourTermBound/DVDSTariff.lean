module

public import FourTermBound.DVDSFromValues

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

def leftPrice (p : ℕ) (w : ℝ) := exp (returnScale (budget p w)^(10^8:ℕ))

lemma exponent_room {r y : ℝ} (hr : 100 ≤ r) (hy : r^(10^13:ℕ) ≤ y) :
    16*exp (r^(10^8:ℕ)) ≤ exp (y/1000) := by
  have hu : 1 ≤ r := by linarith only [hr]
  let i : ℕ := 10^8
  have h₁ : 100*r^i ≤ r^(i+1) := power_step hr (by omega)
  have h₂ : 100*r^(i+1) ≤ r^(i+2) := power_step hr (by omega)
  have h₃ : 100*r^(i+2) ≤ r^(10^13:ℕ) := power_step hr (by unfold i;decide)
  apply (mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp 16] : 16 ≤ exp 16)
    (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  change 16+r^i ≤ _
  have aux (x a b z v : ℝ) (h₀ : 1 ≤ x) (ha : 100*x ≤ a) (hb : 100*a ≤ b)
      (hz : 100*b ≤ z) (hv : z ≤ v) : 16+x ≤ v/1000 := by
    linarith only [h₀,ha,hb,hz,hv]
  exact aux _ _ _ _ _ (one_le_pow₀ hu) h₁ h₂ h₃ hy

lemma left_room (call : Call p C δ w t I f U) : 16*leftPrice p w ≤ hessianPrice p := by
  have hb := call.forecast.large.trans (budget_ge p w)
  have hr : 100 ≤ returnScale (budget p w) :=
    hb.trans (le_self_pow₀ (by linarith only [hb]) (by decide))
  exact exponent_room hr call.late.ds

namespace Return

def Small (R : Return O) : Prop :=
  ∀ (s : Vec I.n) (e : Vec 32), UnitBox s → UnitBox e →
    ∀ u ∈ S.J.support, ∀ v ∈ S.V.support, ∀ x, UnitBox x →
      Bounded (R.leftAt s e u v x).1 (leftPrice p w) ∧
      Bounded (R.leftAt s e u v x).2 (leftPrice p w)

theorem Small.bound {R : Return O} (h : R.Small) (call : Call p C δ w t I f U) :
    R.BoundedLeft := by
  have hh := left_room call
  have hu : 0 ≤ leftPrice p w := (exp_pos _).le
  have hl : leftPrice p w ≤ hessianPrice p := by linarith only [hh,hu]
  constructor
  · intro i j l
    obtain ⟨u,hu⟩ := S.J.present
    obtain ⟨v,hv⟩ := S.V.present
    have hs : UnitBox (0:Vec I.n) := fun _ => ⟨le_rfl,zero_le_one⟩
    have he : UnitBox (0:Vec 32) := fun _ => ⟨le_rfl,zero_le_one⟩
    exact (from_values (R.left.Z i) (args (S:=S) 0 0 u v)
      (fun x hx => (h 0 0 hs he u hu v hv x hx).2 i) j l).trans hh
  · intro s e hs he u hu v hv x hx
    have hp := h s e hs he u hu v hv x hx
    exact ⟨fun i => (hp.1 i).trans hl,fun i => (hp.2 i).trans hl⟩

end Return
end DS
end FourTerm
