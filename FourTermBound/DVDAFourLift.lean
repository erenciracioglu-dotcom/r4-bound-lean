module

public import FourTermBound.DVDABucket
public import FourTermBound.DVDASixfold
public import FourTermBound.DVDAMissingSums

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DA.Model
open scoped Pointwise
variable {G : Type} [AddCommGroup G] {S T : Finset G}
  {p q n m d : ℕ} {x y z : G} {L H : G →+ ℤ}

variable [DecidableEq G] {b : ℝ} {f : G →+ ℝ} {j k : ℤ}
attribute [local irreducible] npowRec

variable {U : Finset G} {a b' : ZMod q}

def shadow (q : ℕ) (f : G →+ ℝ) (x : G) : ZMod q := ⌊f x⌋

lemma shadow_inj (hf : Safe q (space S) f) (hs : U ⊆ S) (hb : Batch f U) :
    Set.InjOn (shadow q f) U := by
  intro x hx y hy he
  apply sub_eq_zero.mp
  refine hf.force (j:=⌊f x⌋-⌊f y⌋) (diff_in (hs hx) (hs hy)) ?_ ?_
  · rw [Int.cast_sub]
    exact sub_eq_zero.mpr he
  rw [map_sub,Int.cast_sub]
  exact (bucket_gap (hb _ hx _ hy)).trans_lt (by norm_num)

structure Match (q : ℕ) (S : Finset G) (f : G →+ ℝ) (a : ZMod q) (x : G) : Prop where
  mem : x ∈ 2 • S - 2 • S
  error : ∃ j : ℤ, (j:ZMod q) = a ∧ |f x - j| ≤ 1/4

omit [DecidableEq G] in
lemma pre_sum (h : Sums (U.image (shadow q f)) a) :
    ∃ x ∈ U, ∃ y ∈ U, shadow q f x + shadow q f y = a := by
  obtain ⟨t,ht,hu⟩ := h
  obtain ⟨x,hx,hxt⟩ := mem_image.mp ht
  obtain ⟨y,hy,hyt⟩ := mem_image.mp hu
  exact ⟨_,hx,_,hy,by rw [hxt,hyt,add_sub_cancel]⟩

theorem pull_four (hs : U ⊆ S) (hb : Batch f U)
    (h : Four (U.image (shadow q f)) a) : ∃ x, Match q S f a x := by
  obtain ⟨u,hu,hv⟩ := h
  obtain ⟨x,hx,y,hy,hxy⟩ := pre_sum hu
  obtain ⟨z,hz,t,ht,hzt⟩ := pre_sum hv
  refine ⟨z+t-(x+y),?_,⌊f z⌋+⌊f t⌋-(⌊f x⌋+⌊f y⌋),?_,?_⟩
  · rw [two_nsmul]
    exact Finset.mem_sub.mpr ⟨_,Finset.mem_add.mpr ⟨_,hs hz,_,hs ht,rfl⟩,
      _,Finset.mem_add.mpr ⟨_,hs hx,_,hs hy,rfl⟩,rfl⟩
  · unfold shadow at hzt hxy
    rw [Int.cast_sub,Int.cast_add,Int.cast_add,hzt,hxy,add_sub_cancel_left]
  rw [map_sub,map_add,map_add,Int.cast_sub,Int.cast_add,Int.cast_add,abs_le]
  constructor <;> linarith only [abs_le.mp (bucket_gap (hb z hz x hx)),
    abs_le.mp (bucket_gap (hb t ht y hy))]

end DA.Model
end FourTerm
