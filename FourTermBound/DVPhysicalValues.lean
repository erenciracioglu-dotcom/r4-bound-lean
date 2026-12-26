module

public import FourTermBound.DVCodeCollapse
public import FourTermBound.DVFromPresentation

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


variable {i : Fin A.a} {Y : ℝ}

open MeasureTheory
open scoped ENNReal
open DL DL.Code FiberSum.Split.Whole
variable {γ σ χ : Type} [Fintype γ] [DecidableEq γ] 
  {u : Inputs A} {L : A.Coeff}

def centeredAt (A : Chart p w U) (L : A.Coeff) (m : Mono A.total) :=
  ordinary L m - (if m = mon none none then A.b else 0)

def targets (A : Chart p w U) (Z : Table I.n j) (s : Face j) :=
  height A (site (I:=I) Z s)

def cutoff (A : Chart p w U) (Z : Table I.n j) := ∏ v, vertexCut A Z v

lemma cutoff_nn (A : Chart p w U) (Z : Table I.n j) : 0 ≤ cutoff A Z :=
  prod_nonneg fun _ _ => (trim_range _).1

lemma read_centered (A : Chart p w U) (L : A.Coeff) (X : Table A.total j)
    (s : Face j) (k : Fin d) :
    values X (centeredAt A L) s k =
      DM.readAt L.val (A.homogeneous (point (rows X) s)) k/2 - A.b k := by
  rw [values,readR_at,← show DM.Cube.vertex (hom (rows X)) s =
    A.homogeneous (point (rows X) s) from A.cube_hom _ _]
  rw [read_ordinary]
  simp only [centeredAt,Pi.sub_apply,whenAt,mul_sub,sum_sub_distrib]
  congr 1
  rw [sum_eq_single (mon none none)]
  · simp [atMono,mon,hom_none]
  · intro m _ he
    simp [he]
  simp

lemma physical (call : Call p C δ w t I f U) (u : Inputs A) (X : Table A.total j)
    (s : Face j) (k : Fin d) :
    values X (centeredAt A (A.coefficients call u)) s k =
      (U.C k).eval (site (I:=I) (siteTable X u) s) - A.b k := by
  rw [read_centered,A.observed,read_table,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]

theorem fits_prior (call : Call p C δ w t I f U) (u : Inputs A) (X : Table A.total j) :
    Fits U.W X (centeredAt A (A.coefficients call u)) (targets A (siteTable X u)) := by
  intro s
  constructor
  · intro i
    simp only [rowValue,physical,mul_sub,sum_sub_distrib]
    exact sub_eq_zero.mpr ((call.ranked.inside _ i).trans (A.center i).symm)
  intro k
  rw [physical]
  rfl

include call in
lemma physical_cut (u : Inputs A) (X : Table A.total j)
    (h : Tight X (centeredAt A (A.coefficients call u)) (targets A (siteTable X u))
      (chartWidth (B p) w/10)) :
    cutoff A (siteTable X u) = 1 := by
  apply prod_eq_one
  intro v _
  apply cut_full call _ v
  intro s k
  have hs := h s k
  rw [physical] at hs
  exact hs

end LiftLaw
end DN
end FourTerm
