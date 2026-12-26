module

public import FourTermBound.DVHatExpansion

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

open Cubes Cubes.Count
variable {j q : ℕ} {V : Progressions A.total} {s : ℝ}

namespace LiftLaw
variable (call : Call p C δ w t I f U)

variable {Q : ℕ} {x y : Pt I.n} {h : ℝ} {e : Assign A j q}

variable {M : ℕ}
variable {X Y : Table I.n j} {W : Table I.n j → ℂ}

variable {Φ : Table A.total j → A.Coeff → ℝ} {L : LongTable A j} {m₀ : Assign A j (modulus L)}

lemma zero_weight (hq : (q:ℝ) ≤ exp (b^6)) :
    SmoothWeight A b q (fun _ : Table I.n j => 0) := by
  refine ⟨hq,fun _ _ => ?_,by simp,?_⟩
  · rw [norm_zero]
    positivity
  intro _ _ _ _ _ _ _ h hh _ _
  simp only [sub_zero,norm_zero]
  positivity

lemma empty_weight (hq : (modulus L:ℝ) ≤ exp (b^6))
    (hh : ∀ y ∈ cubes j (actual (A:=A) V), pattern L y ≠ m₀) :
    HasWeight call V b Φ L m₀ := by
  refine ⟨_,zero_weight hq,?_⟩
  intro g _
  have he : assigned call V g Φ L m₀ = 0 := by
    rw [assigned,cavg,sum_eq_zero,zero_div]
    exact fun y hy => ite_eq_right (hh y hy)
  simp [he,spatialModel,cavg]
  positivity

variable (H : LiftLaw A)

/-- The remaining weight calculation in DO §§2-3. The chart
hypothesis on the dual rows is stated separately. -/
def Weighted (H : LiftLaw A) (call : Call p C δ w t I f U) (b : ℝ) :=
  ∃ D : Products p A.a (DS.rest p A.a),
    ∀ (j : ℕ) (hj : j ≤ 3) (V : Progressions A.total), DI.Slice b A.box V →
    ∃ Φ, H.FiberData D hj b V Φ ∧
      ∀ x ∈ cubes j (longer (A:=A) V), passes D hj b x →
        ∀ y ∈ cubes j (actual (A:=A) V), HasWeight call V b Φ x (pattern x y)

lemma Weighted.expansion (hb : B p ≤ b) (hd : DualBounds A b) (h : H.Weighted call b) :
    H.FiberExpansion call b := by
  obtain ⟨D,hD⟩ := h
  refine ⟨D,?_⟩
  intro j hj V hv
  obtain ⟨Φ,hf,hw⟩ := hD j hj V hv
  refine ⟨Φ,hf,?_⟩
  intro x hx hp y hy
  exact expand_weight call hb hd hj hv (modulus_pos hp) (hw x hx hp y hy)

theorem weighted_comparison (hb : B p ≤ b) (hb' : b^3 ≤ P p)
    (hd : DualBounds A b) (h : H.Weighted call b) : H.Comparison call b :=
  H.compare_cubes call hb hb' (Weighted.expansion call H hb hd h)

end LiftLaw
end DN

end FourTerm
