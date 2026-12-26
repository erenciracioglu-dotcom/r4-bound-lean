module

public import FourTermBound.DVDOIntegrate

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

namespace LiftLaw
open Cubes Cubes.Count FiberSum FiberSum.Split Matrix
variable (call : Call p C δ w t I f U) {j : ℕ}
  {D : Products p A.a (DS.rest p A.a)} {hj : j ≤ 3} {X : Table A.total j}
  {x : LongTable A j} {y : ActualTable A j} {V : Progressions A.total}

variable {Z Z' : Table I.n j} {r : ℝ}

variable {q : ℕ} {e : Assign A j q} {m₀ : Assign A j (modulus x)}
  {Φ : Table A.total j → A.Coeff → ℝ} {g : Face j → Pt I.n → ℂ}

variable {y₀ : ActualTable A j}

variable {F : ActualTable A j → Table I.n j → ℝ} {W : Table I.n j → ℝ}

theorem average_loss (hb : B p ≤ b) (hE : b^100 ≤ E p)
    (hd : DualBounds A b) (hv : DI.Slice b A.box V) (hx : x ∈ cubes j (longer (A:=A) V))
    (h : passes D hj b x) (hp : Projection call V b Φ x y₀ F W) (hz : Z ∈ siteCubes I j) :
    ‖cavg (cubes j (actual (A:=A) V)) (loaded x (pattern x y₀) F Z) -
      combined hj x y₀ W Z * outputAvg A V (pattern x y₀) (observed A Z)‖ ≤ exp (-(b^13)) := by
  rw [← tag_avg,← cavg.mul]
  by_cases hc : ∀ s, innerSite A (site (I:=I) Z s)
  · rw [← cavg.sub]
    apply (cavg.norm_le_avg _ _).trans
    apply (avg.mono (fun y hy => point_loss call hb hE hv hx h hp hy hz)).trans
    rw [avg.mul]
    apply (mul_le_mul_of_nonneg_left (mass_bound call hj hv hb hd (pattern x y₀) hc)
      (exp_pos _).le).trans
    rw [mul_comm]
    exact error_cost (A.big.trans hb) (by decide) (by decide)
  rw [cavg.congr (fun y hy => away_loss call (hj:=hj) hp hy hz hc),sub_self,norm_zero]
  exact (exp_pos _).le

lemma insertion_cap (hg : ∀ s y, ‖g s y‖ ≤ 1) (Z : Table I.n j) :
    ‖insertion (I:=I) g Z‖ ≤ 1 := by
  rw [insertion,norm_prod]
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => hg _ _)

theorem weight_of_projection (hb : B p ≤ b) (hE : b^100 ≤ E p)
    (hd : DualBounds A b) (hv : DI.Slice b A.box V) (hx : x ∈ cubes j (longer (A:=A) V))
    (h : passes D hj b x) (hy : y₀ ∈ cubes j (actual (A:=A) V))
    (hp : Projection call V b Φ x y₀ F W) : HasWeight call V b Φ x (pattern x y₀) := by
  refine ⟨_,smooth_product call hb (actual_inside hv hx hy) h hp.regular,?_⟩
  intro g hg
  rw [assigned_avg call hv hx hp,spatialModel]
  apply cavg.dist (Count.present _ _)
  intro Z hz
  rw [← sub_mul,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (insertion_cap hg Z)).trans
    (average_loss call hb hE hd hv hx h hp hz)

variable (H : LiftLaw A)

/-- This leaves the real evaluation law and coefficient sheet
estimates as an explicit requirement for each attained assignment. -/
def Projected (H : LiftLaw A) (call : Call p C δ w t I f U) (b : ℝ) :=
  ∃ D : Products p A.a (DS.rest p A.a),
    ∀ (j : ℕ) (hj : j ≤ 3) (V : Progressions A.total), DI.Slice b A.box V →
    ∃ Φ, H.FiberData D hj b V Φ ∧
      ∀ x ∈ cubes j (longer (A:=A) V), passes D hj b x →
        ∀ y ∈ cubes j (actual (A:=A) V), ∃ F W, Projection call V b Φ x y F W

theorem Projected.weighted (hb : B p ≤ b) (hE : b^100 ≤ E p)
    (hd : DualBounds A b) (h : H.Projected call b) : H.Weighted call b := by
  obtain ⟨D,hD⟩ := h
  refine ⟨D,?_⟩
  intro j hj V hv
  obtain ⟨Φ,hΦ,hp⟩ := hD j hj V hv
  refine ⟨Φ,hΦ,?_⟩
  intro x hx h y hy
  obtain ⟨F,W,he⟩ := hp x hx h y hy
  exact weight_of_projection call hb hE hd hv hx h hy he

end LiftLaw
end DN
end FourTerm
