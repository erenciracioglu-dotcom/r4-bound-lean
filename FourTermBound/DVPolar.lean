module

public import FourTermBound.DVTwoShifts

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DM
open DK Grid
variable {κ : Type} [DecidableEq κ] {n d : ℕ} {I : Box} {U : Fiber I d}

def col (X : Panel n κ) (s : κ) : Pt n := fun i => X i s

def plainPart (Q : Quad n) (x : Pt n) := ∑ i, Q.l i * x i

def root (o s : κ) : ℝ := if s = o then 1 else 0

def raw (o : κ) (Q : Quad n) (X : Panel n κ) (s t : κ) :=
  root o s * root o t * Q.c + root o s * plainPart Q (col X t) +
    bilinear Q (col X s) (col X t)

/-- Twice the symmetric matrix for the homogeneous polynomial.
Diagonal entries must be divided by two to read ordinary coefficients.
Every mixed coefficient, including those using the root, is read once. -/
def polar (o : κ) (U : Fiber I d) (X : Panel I.n κ) (s t : κ) : Vec d :=
  fun k => raw o (U.C k) X s t + raw o (U.C k) X t s

lemma polar_swap (o : κ) (U : Fiber I d) (X : Panel I.n κ) (s t : κ) :
    polar o U X s t = polar o U X t s := by
  funext k
  exact add_comm _ _

lemma as_difference (o : κ) (Q : Quad n) (X : Panel n κ) (s t : κ) :
    raw o Q X s t + raw o Q X t s =
      2*root o s*root o t*Q.eval 0 +
      root o s*((Q.eval (col X t)-Q.eval (-(col X t)))/2) +
      root o t*((Q.eval (col X s)-Q.eval (-(col X s)))/2) +
      (Q.eval (0+col X s+col X t) - Q.eval (0+col X s) -
        (Q.eval (0+col X t) - Q.eval 0)) := by
  have hh (x : Pt n) : (Q.eval x - Q.eval (-x))/2 = plainPart Q x := by
    simp only [Quad.eval,Pi.neg_apply,Int.cast_neg,mul_neg,neg_mul,neg_neg,sum_neg_distrib,plainPart]
    ring
  rw [hh,hh,DK.delta]
  have h₀ : Q.eval 0 = Q.c := by simp [Quad.eval]
  rw [h₀]
  unfold raw
  ring

lemma polar_inside {R : ℝ} (h : Ranked U R) (o : κ) (X : Panel I.n κ) (s t : κ) :
    U.W.mem (polar o U X s t) := by
  intro j
  have hx (x : Pt I.n) : (∑ k, (U.W.rows j k:ℝ)*(U.C k).eval x) = 0 := h.inside x j
  have hh (x : Pt I.n) (r : ℝ) :
      (∑ k, (U.W.rows j k:ℝ) * (r * (((U.C k).eval x - (U.C k).eval (-x))/2))) = 0 := by
    have e (k) : (U.W.rows j k:ℝ) * (r * (((U.C k).eval x - (U.C k).eval (-x))/2)) =
        (r/2) * ((U.W.rows j k:ℝ) * (U.C k).eval x - (U.W.rows j k:ℝ) * (U.C k).eval (-x)) := by ring
    simp only [e,← mul_sum,sum_sub_distrib,hx,sub_zero,mul_zero]
  simp only [rowValue,polar,as_difference,mul_add,sum_add_distrib]
  rw [hh,hh]
  simp only [mul_sub, sum_sub_distrib, mul_left_comm (↑(U.W.rows j _):ℝ) (2*root o _*root o _),
    ← mul_sum,hx]
  ring

lemma plain_add (Q : Quad n) (x y : Pt n) : plainPart Q (x+y) = plainPart Q x + plainPart Q y := by
  simp only [plainPart,Pi.add_apply,Int.cast_add,mul_add,sum_add_distrib]

lemma bilinear_add_left (Q : Quad n) (x y z : Pt n) :
    bilinear Q (x+y) z = bilinear Q x z + bilinear Q y z := by
  simp only [bilinear,Pi.add_apply,Int.cast_add,mul_add,add_mul,sum_add_distrib]

lemma bilinear_add_right (Q : Quad n) (x y z : Pt n) :
    bilinear Q x (y+z) = bilinear Q x y + bilinear Q x z := by
  simp only [bilinear,Pi.add_apply,Int.cast_add,mul_add,sum_add_distrib]

omit [DecidableEq κ] in
lemma col_add (X Y : Panel n κ) (s : κ) : col (X+Y) s = col X s + col Y s := rfl

lemma raw_delta (o : κ) (Q : Quad n) (X Y Z : Panel n κ) (s t : κ) :
    raw o Q (X+Y+Z) s t - raw o Q (X+Y) s t - (raw o Q (X+Z) s t - raw o Q X s t) =
      bilinear Q (col Y s) (col Z t) + bilinear Q (col Z s) (col Y t) := by
  simp only [raw,col_add,plain_add,bilinear_add_left,bilinear_add_right]
  ring

omit [DecidableEq κ] in
lemma row_bilinear (Q : Quad n) (i j : Fin n) (a c : κ → ℤ) (y z : ℕ) (s t : κ) :
    bilinear Q (col (stepRow i a y) s) (col (stepRow j c z) t) =
      Q.q i j * y * a s * z * c t := by
  simp [bilinear,col,stepRow,mul_ite,ite_mul]
  ring

end DM
end FourTerm
