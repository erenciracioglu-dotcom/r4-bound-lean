module

public import FourTermBound.DVPolarMode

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
variable [Fintype κ] {o : κ} {w : κ → ℤ}

def mulPt (X : Panel n κ) (w : κ → ℤ) : Pt n := fun i => ∑ s, X i s * w s

def readAt (Y : κ → κ → Vec d) (w : κ → ℤ) : Vec d :=
  fun j => ∑ s, ∑ t, (w s:ℝ)*w t*Y s t j

omit [DecidableEq κ] in
lemma plain_mulPt (Q : Quad n) (X : Panel n κ) (w : κ → ℤ) :
    plainPart Q (mulPt X w) = ∑ s, (w s:ℝ) * plainPart Q (col X s) := by
  simp only [plainPart,mulPt,col,Int.cast_sum,Int.cast_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun s _ => sum_congr rfl fun i _ => by ring

omit [DecidableEq κ] in
lemma bilinear_mulPt_left (Q : Quad n) (X : Panel n κ) (w : κ → ℤ) (y : Pt n) :
    bilinear Q (mulPt X w) y = ∑ s, (w s:ℝ)*bilinear Q (col X s) y := by
  simp only [bilinear,mulPt,col,Int.cast_sum,Int.cast_mul,mul_sum,sum_mul]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  exact sum_congr rfl fun s _ => sum_congr rfl fun j _ => by ring

omit [DecidableEq κ] in
lemma bilinear_mulPt_right (Q : Quad n) (x : Pt n) (X : Panel n κ) (w : κ → ℤ) :
    bilinear Q x (mulPt X w) = ∑ t, (w t:ℝ)*bilinear Q x (col X t) := by
  simp only [bilinear,mulPt,col,Int.cast_sum,Int.cast_mul,mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  exact sum_congr rfl fun t _ => sum_congr rfl fun j _ => by ring

lemma raw_reads (Q : Quad n) (X : Panel n κ) (hw : w o = 1) :
    ∑ s, ∑ t, (w s:ℝ)*w t*raw o Q X s t = Q.eval (mulPt X w) := by
  change _ = Q.c + plainPart Q (mulPt X w) + bilinear Q (mulPt X w) (mulPt X w)
  rw [plain_mulPt,bilinear_mulPt_left]
  simp only [bilinear_mulPt_right,raw,mul_add,sum_add_distrib,mul_sum]
  congr 1
  · congr 1
    · simp [root,ite_mul,mul_ite,hw]
    simp [root,ite_mul,mul_ite,hw]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_assoc _ _ _

theorem read_polar (U : Fiber I d) (X : Panel I.n κ) (hw : w o = 1) (j : Fin d) :
    readAt (polar o U X) w j = 2*(U.C j).eval (mulPt X w) := by
  simp only [readAt,polar,mul_add,sum_add_distrib]
  rw [two_mul,raw_reads _ _ hw,← raw_reads (U.C j) X hw]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [DecidableEq κ] in
lemma mulPt_add (X Y : Panel n κ) (w : κ → ℤ) :
    mulPt (X+Y) w = mulPt X w + mulPt Y w := by
  funext i
  simp only [mulPt,Pi.add_apply,add_mul,sum_add_distrib]

def dotInt (a w : κ → ℤ) := ∑ s, a s*w s

omit [DecidableEq κ] in
lemma mulPt_step {a : κ → ℤ} (i : Fin n) (y : ℕ) (h : dotInt a w = 0) :
    mulPt (stepRow i a y) w = 0 := by
  funext j
  by_cases hj : j = i
  · subst j
    unfold dotInt at h
    simp only [mulPt,stepRow,ite_true,Pi.zero_apply,mul_assoc,← mul_sum,h,mul_zero]
  simp [mulPt,stepRow,hj]

end DM
end FourTerm
