module

public import FourTermBound.DVRationalAt

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DE
variable {I : Box} {m n d k q D Q t : ℕ} {a b c u v r R L : ℝ}
  {V W : Progressions I.n} {x y : Vec I.n}

open DH Smoothing
variable {G : Law d 1} {E A K p e f M N : Vec d}

def Times (q : ℕ) (u : ℝ) : Prop := ∃ z : ℤ, u = q*(z:ℝ)
def Whole (q : ℕ) (p : Vec d) := ∀ i, Times q (p i)
def HasDen (q : ℕ) (p : Vec d) := ∀ i, Times 1 (q*p i)

lemma Times.zero (q : ℕ) : Times q 0 := ⟨0,by simp⟩

lemma Times.int (s : ℤ) : Times 1 (s:ℝ) := ⟨s,by simp⟩

lemma Times.cast (hu : Times q u) : Times 1 u := by
  obtain ⟨s,rfl⟩ := hu
  exact ⟨q*s,by simp⟩

lemma Times.add (hu : Times q u) (hv : Times q v) : Times q (u+v) := by
  obtain ⟨s,rfl⟩ := hu
  obtain ⟨t,rfl⟩ := hv
  exact ⟨s+t,by simp [mul_add]⟩

lemma Times.sub (hu : Times q u) (hv : Times q v) : Times q (u-v) := by
  obtain ⟨s,rfl⟩ := hu
  obtain ⟨t,rfl⟩ := hv
  exact ⟨s-t,by simp [mul_sub]⟩

lemma Times.sum {ι : Type} (s : Finset ι) (f : ι → ℝ) (h : ∀ i, Times q (f i)) :
    Times q (∑ i ∈ s, f i) := by
  choose z hz using h
  exact ⟨∑ i ∈ s, z i,by simp only [Int.cast_sum,hz,mul_sum]⟩

lemma Times.mul (hu : Times q u) (hv : Times 1 v) : Times q (u*v) := by
  obtain ⟨s,rfl⟩ := hu
  obtain ⟨t,rfl⟩ := hv
  exact ⟨s*t,by simp [mul_assoc]⟩

lemma Times.product (hu : Times (q*D) u) (hv : Times 1 (D*v)) :
    Times q (u*v) := by
  obtain ⟨s,rfl⟩ := hu
  obtain ⟨t,ht⟩ := hv
  refine ⟨s*t,?_⟩
  rw [Nat.cast_one,one_mul] at ht
  rw [Nat.cast_mul,Int.cast_mul,← ht]
  ring

lemma Whole.add (hp : Whole q p) (he : Whole q E) : Whole q (p+E) :=
  fun i => (hp i).add (he i)

lemma Whole.cross (G : Law d 1) (hp : Whole (q*D) p) (he : HasDen D E) :
    Times q (G.cross p E 0) := by
  apply Times.sum
  intro i
  apply Times.sum
  intro j
  rw [mul_assoc,mul_comm]
  exact ((hp i).product (he j)).mul (.int _)

lemma HasDen.int (q : ℕ) (z : Pt d) : HasDen q (asReal z) :=
  fun i => Times.cast (q:=q) ⟨z i,rfl⟩

lemma Whole.as_integer (hp : Whole q p) : ∃ z : Pt d, p = asReal z := by
  choose z hz using fun i => (hp i).cast
  exact ⟨z,funext fun i => by simpa only [asReal,Nat.cast_one,one_mul] using hz i⟩

end DE
end FourTerm
