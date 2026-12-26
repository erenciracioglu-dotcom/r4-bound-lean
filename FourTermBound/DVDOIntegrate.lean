module

public import FourTermBound.DVDOCombine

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

def loaded (x : LongTable A j) (m : Assign A j (modulus x))
    (F : ActualTable A j → Table I.n j → ℝ) (Z : Table I.n j) (y : ActualTable A j) :=
  rawWeight x F Z y * tagged x m Z y

theorem assigned_point (hv : DI.Slice b A.box V) (hx : x ∈ cubes j (longer (A:=A) V))
    (hp : Projection call V b Φ x y₀ F W)
    (hy : y ∈ cubes j (actual (A:=A) V)) (g : Face j → Pt I.n → ℂ) :
    (if pattern x y = pattern x y₀ then model call (rows (combine x y)) g (Φ (combine x y)) else 0) =
      cavg (siteCubes I j) (fun Z => loaded x (pattern x y₀) F Z y * insertion (I:=I) g Z) := by
  by_cases he : pattern x y = pattern x y₀
  · rw [ite_eq_left he,model_at_table call (actual_inside hv hx hy) _
      (fun Z => F y Z * ‖outputAtoms A (observed A Z) y‖) (hp.read y hy he) g,site_cavg]
    apply cavg.congr
    intro Z _
    rw [loaded,tagged,ite_eq_left he,rawWeight,Complex.ofReal_mul,Complex.ofReal_mul,atom_mass]
    ring
  simp [he,loaded,tagged,cavg]

theorem assigned_avg (hv : DI.Slice b A.box V) (hx : x ∈ cubes j (longer (A:=A) V))
    (hp : Projection call V b Φ x y₀ F W) (g : Face j → Pt I.n → ℂ) :
    assigned call V g Φ x (pattern x y₀) =
      cavg (siteCubes I j) (fun Z =>
        cavg (cubes j (actual (A:=A) V)) (loaded x (pattern x y₀) F Z) * insertion (I:=I) g Z) := by
  unfold assigned
  apply (cavg.congr (fun y hy => assigned_point call hv hx hp hy g)).trans
  rw [cavg.comm _ _ (fun y Z => loaded x (pattern x y₀) F Z y * insertion (I:=I) g Z)]
  simp only [cavg.mul_right]

lemma point_loss (hb : B p ≤ b) (hE : b^100 ≤ E p)
    (hv : DI.Slice b A.box V) (hx : x ∈ cubes j (longer (A:=A) V))
    (h : passes D hj b x) (hp : Projection call V b Φ x y₀ F W)
    (hy : y ∈ cubes j (actual (A:=A) V)) (hz : Z ∈ siteCubes I j) :
    ‖loaded x (pattern x y₀) F Z y-combined hj x y₀ W Z*tagged x (pattern x y₀) Z y‖ ≤
      exp (-(b^40))*‖tagged x (pattern x y₀) Z y‖ := by
  rw [loaded,← sub_mul,norm_mul]
  by_cases he : pattern x y = pattern x y₀
  · exact mul_le_mul_of_nonneg_right (close_weight call hb hE hv hx h hp hy he hz) (norm_nonneg _)
  simp [tagged,he]

lemma away_loss (hp : Projection call V b Φ x y₀ F W)
    (hy : y ∈ cubes j (actual (A:=A) V)) (hz : Z ∈ siteCubes I j)
    (hoff : ¬ ∀ s, innerSite A (site (I:=I) Z s)) :
    loaded x (pattern x y₀) F Z y = combined hj x y₀ W Z*tagged x (pattern x y₀) Z y := by
  have hw : W Z = 0 := by_contra fun hn => hoff (hp.regular.support Z hz hn)
  by_cases he : pattern x y = pattern x y₀
  · have hf : F y Z = 0 := by_contra fun hn => hoff (hp.support _ hy he _ hz hn)
    simp [loaded,rawWeight,hf,combined,hw]
  simp [loaded,tagged,he]

end LiftLaw
end DN
end FourTerm
