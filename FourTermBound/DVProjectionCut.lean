module

public import FourTermBound.DVOutputSites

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

/-- A scalar cutoff, one on the specified support and zero at 1/2. -/
def trim (t : ℝ) := max 0 (min 1 (2-4*|t|))

lemma trim_range (t : ℝ) : 0 ≤ trim t ∧ trim t ≤ 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

lemma trim_one {t : ℝ} (ht : |t| ≤ 1/4) : trim t = 1 := by
  rw [trim,min_eq_left (by linarith only [ht]),max_eq_right zero_le_one]

lemma trim_zero {t : ℝ} (ht : 1/2 ≤ |t|) : trim t = 0 := by
  rw [trim,max_eq_left ((min_le_right _ _).trans (by linarith only [ht]))]

lemma trim_lip (t s : ℝ) : |trim t - trim s| ≤ 4*|t-s| := by
  have hh := abs_sub_abs_le_abs_sub t s
  have hh' := abs_sub_abs_le_abs_sub s t
  rw [abs_sub_comm s t] at hh'
  simp only [trim,min_def,max_def,abs_le]
  split_ifs <;> constructor <;> linarith [abs_nonneg (t-s)]

def vertexCut (A : Chart p w U) (Z : Table I.n j) (v : Face j × Fin d) :=
  trim (normalizedError A (site (I:=I) Z v.1) v.2)

include call in
lemma cut_full (hs : ∀ s i, |error A (site (I:=I) Z s) i| ≤ chartWidth (B p) w/10) :
    ∀ v, vertexCut A Z v = 1 := by
  intro v
  have hv : 0 < chartWidth (B p) w := mul_pos (exp_pos _) call.width
  apply trim_one
  rw [normalizedError,abs_div,abs_of_pos hv,div_le_iff₀ hv]
  linarith only [hs v.1 v.2,hv]

include call in
lemma cut_small (he : ∀ v, vertexCut A Z v ≠ 0) :
    ∀ s, innerSite A (site (I:=I) Z s) := by
  intro s i
  have hv : 0 < chartWidth (B p) w := mul_pos (exp_pos _) call.width
  by_contra! hh
  apply he (s,i)
  apply trim_zero
  rw [normalizedError,abs_div,abs_of_pos hv,le_div_iff₀ hv]
  linarith only [hh]

lemma cut_move (hm : Move A Z Z' r) (v) : |vertexCut A Z v-vertexCut A Z' v| ≤ 4*r :=
  (trim_lip _ _).trans (mul_le_mul_of_nonneg_left (hm v.1 v.2) (by norm_num))

end LiftLaw
end DN
end FourTerm
