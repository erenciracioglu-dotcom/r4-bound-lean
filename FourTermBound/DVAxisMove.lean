module

public import FourTermBound.DVOrbitPack
public import FourTermBound.DVBuckets

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
variable {n a l d k : ℕ}

namespace Blocks
variable (R : Blocks n a l)

lemma x_inj (i i' : Fin a) (j j' : Fin l) :
    R.x i j = R.x i' j' ↔ i = i' ∧ j = j' := by
  simp only [x,EmbeddingLike.apply_eq_iff_eq,Prod.mk.injEq,Fin.ext_iff]
  omega

lemma y_inj (i i' : Fin a) (j j' : Fin l) :
    R.y i j = R.y i' j' ↔ i = i' ∧ j = j' := by
  simp only [y,EmbeddingLike.apply_eq_iff_eq,Prod.mk.injEq,Fin.ext_iff]
  omega

lemma x_ne_y (i i' : Fin a) (j j' : Fin l) : R.x i j ≠ R.y i' j' := by
  simp only [x,y,ne_eq,EmbeddingLike.apply_eq_iff_eq,Prod.mk.injEq,Fin.ext_iff]
  omega

lemma r_ne_x (i i' : Fin a) (j : Fin l) : R.r i ≠ R.x i' j := by
  simp only [x,r,ne_eq,EmbeddingLike.apply_eq_iff_eq,Prod.mk.injEq,Fin.ext_iff,Fin.val_zero]
  omega

lemma r_ne_y (i i' : Fin a) (j : Fin l) : R.r i ≠ R.y i' j := by
  simp only [y,r,ne_eq,EmbeddingLike.apply_eq_iff_eq,Prod.mk.injEq,Fin.ext_iff,Fin.val_zero]
  omega

def xBox (U : Progressions n) (i : Fin a) : Box :=
  ⟨l,fun j => U.len (R.x i j),fun _ => U.nonempty _⟩

def xShift (i : Fin a) (s : Pt l) : Pt n :=
  fun t => ∑ j, if R.x i j = t then s j else 0

lemma x_apply (i : Fin a) (s : Pt l) (j : Fin l) :
    R.xShift i s (R.x i j) = s j := by
  simp [xShift,R.x_inj]

lemma x_fits {U : Progressions n} {i : Fin a} {s t : Pt l}
    (hs : s ∈ (R.xBox U i).sites) (ht : t ∈ (R.xBox U i).sites) :
    Pack.Fits U.box (R.xShift i s - R.xShift i t) := by
  intro j
  by_cases h : ∃ v, R.x i v = j
  · obtain ⟨v,rfl⟩ := h
    have h₁ := ((R.xBox U i).mem s).mp hs v
    have h₂ := ((R.xBox U i).mem t).mp ht v
    rw [Pi.sub_apply,x_apply,x_apply,abs_le]
    change _ ∧ _ < (U.len (R.x i v):ℤ) at h₁ h₂
    change -(U.len (R.x i v):ℤ) ≤ _ ∧ _ ≤ (U.len (R.x i v):ℤ)
    omega
  · push Not at h
    simp [xShift,h]

end Blocks

namespace DJ
variable (R : Blocks n a l) (U : Progressions n)

lemma y_step (i : Fin a) (j : Fin l) (x : Pt n) (m : Fin n) :
    U.point (x+axis (R.y i j)) m =
      U.point x m + if m = R.y i j then (U.step:ℤ) else 0 := by
  by_cases he : m = R.y i j <;> simp [he,Progressions.point,axis,mul_add,add_assoc]

lemma y_output (i h : Fin a) (j : Fin l) (x : Pt n) :
    output R U (x+axis (R.y i j)) h =
      output R U x h + if h = i then U.point x (R.x i j) * U.step else 0 := by
  simp only [output,Blocks.products,y_step,R.r_ne_y,R.x_ne_y,ite_false,add_zero,R.y_inj,
    mul_add,sum_add_distrib]
  by_cases he : h = i
  · subst h
    simp [mul_ite,add_assoc]
  · simp [he]

lemma r_output (i h : Fin a) (m : ℤ) (x : Pt n) :
    output R U (x + m • axis (R.r i)) h =
      output R U x h + if h = i then (U.step:ℤ)*m else 0 := by
  have hx (j) : R.x h j ≠ R.r i := (R.r_ne_x _ _ _).symm
  have hy (j) : R.y h j ≠ R.r i := (R.r_ne_y _ _ _).symm
  have he : R.r h = R.r i ↔ h = i := by simp [Blocks.r]
  have hv (t : Fin n) : (m • axis (R.r i)) t = if t = R.r i then m else 0 := by
    rw [Pi.smul_apply,zsmul_eq_mul]
    simp [axis,Pi.single_apply]
  simp only [output,Blocks.products,Progressions.point,Pi.add_apply,hv,
    hx,hy,he,ite_false,add_zero]
  split <;> ring

end DJ
end FourTerm
