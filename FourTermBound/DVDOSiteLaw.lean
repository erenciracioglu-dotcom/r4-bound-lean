module

public import FourTermBound.DVDOArray
public import FourTermBound.DVHatScores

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

open FiberSum.LinearMesh
variable {u : Inputs A}

lemma disintegrate {α β : Type} (Q : Rule α) (f : α → β) (S : Finset β)
    (hs : ∀ u ∈ Q.nodes, f u ∈ S) (g : β → ℂ) :
    Q.capply (fun u => g (f u)) =
      ∑ z ∈ S, (Q.prob (fun u => f u=z):ℂ)*g z := by
  simp only [Rule.capply,Rule.prob,Rule.apply,Complex.ofReal_sum,Finset.sum_mul]
  rw [sum_comm (s:=S)]
  apply sum_congr rfl
  intro i hi
  rw [sum_eq_single_of_mem (f i) (hs i hi)]
  · simp
  intro z _ hz
  simp [Ne.symm hz]

theorem site_law (hx : In (rows X) A.box.sites) (g : Table I.n j → ℂ) :
    (A.prior call).capply (fun u => g (siteTable X u)) =
      ∑ z ∈ siteCubes I j, (spatialProb X z:ℂ)*g z := by
  rw [disintegrate (A.prior call) (siteTable X) _ (fun _ hu => array_inside call hx hu)]
  simp only [drawn_table]

lemma product_at_table (X : Table A.total j) (g : Face j → Pt I.n → ℂ)
    (u : Inputs A) : A.product (rows X) g u = insertion (I:=I) g (siteTable X u) := by
  simp only [insertion,read_table,Chart.product]

theorem model_at_table (hx : In (rows X) A.box.sites)
    (Φ : A.Coeff → ℝ) (W : Table I.n j → ℝ)
    (he : ∀ u ∈ (A.prior call).nodes, Φ (A.coefficients call u) = W (siteTable X u))
    (g : Face j → Pt I.n → ℂ) :
    model call (rows X) g Φ =
      ∑ z ∈ siteCubes I j, (spatialProb X z:ℂ) * (W z * insertion (I:=I) g z) := by
  rw [← site_law call hx (fun z => (W z:ℂ)*insertion (I:=I) g z)]
  apply Rule.ccongr
  intro u hu
  rw [product_at_table,he _ hu,mul_comm]

theorem counted (hb : B p ≤ b) (hE : b^100 ≤ E p)
    (hx : In (rows (combine x y)) A.box.sites) (h : passes D hj b x) (Z : Table I.n j) :
    ∃ ε : ℝ, |ε| ≤ exp (-(b^80)) ∧
      (I.sites.card:ℝ)^Fintype.card (Var j) *
        (A.prior call).prob (fun u => siteTable (combine x y) u = Z) =
        if ∀ i, Z i ∈ (linear (rows (combine x y))).range then
          ((linear (rows (combine x y))).range.index:ℝ)^I.n * (siteWeight hj x Z+ε)
        else 0 := by
  rw [drawn_table]
  exact spatial_formula call hb hE hx h Z

end LiftLaw
end DN
end FourTerm
