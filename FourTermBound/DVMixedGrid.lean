module

public import FourTermBound.DVDIChoices

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DP
open Grid DI
variable {I : Box} {b t δ : ℝ} {V : Progressions I.n}

structure SliceData (b : ℝ) (I : Box) where
  V : Progressions I.n
  fits : Slice (b/100) I V
  big : 100 ≤ b

namespace SliceData
variable (R : SliceData b I)

/-- Short axes keep their endpoints exactly. -/
def jump (i : Fin I.n) :=
  if 3*b ≤ log (I.H i) then advance (grain b (I.H i)) R.V.step (R.V.base i).toNat else 0

def length (i : Fin I.n) :=
  if 3*b ≤ log (I.H i) then trim (grain b (I.H i)) (R.V.len i) else R.V.len i

lemma fit (i : Fin I.n) : 0 < R.length i ∧ R.jump i + R.length i ≤ R.V.len i ∧
    (1-lossRate b)*R.V.len i ≤ R.length i := by
  by_cases hl : 3*b ≤ log (I.H i)
  · rw [length,jump,ite_eq_left hl,ite_eq_left hl]
    obtain ⟨h₁,h₂,h₃⟩ :=
      trim_fit (grain_pos b (I.pos i)) (grain_tiny R.big hl (I.pos i) (R.fits.length i))
    refine ⟨h₁,?_,?_⟩
    · rw [add_comm]
      exact (Nat.add_le_add_left (advance_le _ _ _) _).trans h₂
    have hz : (R.V.len i:ℝ) ≤ (trim (grain b (I.H i)) (R.V.len i):ℝ) +
        2*(grain b (I.H i):ℝ) := by exact_mod_cast h₃
    linarith only [hz,grain_loss R.big hl (I.pos i) (R.fits.length i)]
  rw [length,jump,ite_eq_right hl,ite_eq_right hl,zero_add]
  exact ⟨R.V.nonempty i,le_rfl,
    mul_le_of_le_one_left (Nat.cast_nonneg _) (sub_le_self _ (exp_pos _).le)⟩

def inner : Progressions I.n where
  step := R.V.step
  positive := R.V.positive
  base i := R.V.base i + R.V.step * (R.jump i:ℤ)
  len := R.length
  nonempty i := (R.fit i).1

lemma subset : R.inner.support ⊆ R.V.support := by
  intro z hz
  rw [R.V.mem_support]
  intro i
  obtain ⟨j,hj,he⟩ := mem_image.mp ((R.inner.mem_support _).mp hz i)
  have hl : R.jump i + R.inner.len i ≤ R.V.len i := (R.fit i).2.1
  have ht := mem_Ico.mp hj
  refine mem_image.mpr ⟨(R.jump i:ℤ)+j,mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩
  rw [mul_add,← add_assoc]
  exact he

lemma retain (i : Fin I.n) : (1-lossRate b)*R.V.len i ≤ R.inner.len i :=
  (R.fit i).2.2

lemma inner_slice : Slice b I R.inner := by
  refine ⟨R.subset.trans R.fits.subset,
    R.fits.step.trans (exp_le_exp.mpr (by linarith only [R.big])),?_⟩
  intro i
  have hh : 2*exp (-b) ≤ exp (-(b/100)) := by
    apply (mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp 1] : 2 ≤ exp 1)
      (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp]
    linarith only [R.big]
  have hj := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) (I.H i))
  have hk := mul_le_mul_of_nonneg_right (loss_small R.big) (Nat.cast_nonneg (α:=ℝ) (R.V.len i))
  linarith only [hj,hk,R.fits.length i,R.retain i,Nat.cast_nonneg (α:=ℝ) (R.V.len i)]

end SliceData
end DP
end FourTerm
