module

public import FourTermBound.DVDGSlopes

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DI.Sample
namespace DG
variable {n m p d N D k u l : ℕ} {I J : Box} {b R : ℝ}


variable {z w y : Pair} {s : Finset Pair}

variable {U : Fin I.n → ℕ} {i : Fin I.n} {x x' : Pt I.n}


namespace Axes
variable (A B C : Axes m) (V : Progressions m)
  {P : DI.Sample.Path I.n m} {F : Padded I → ℂ} {δ L η : ℝ}

def foot (x : Pt m) := C.put (A.base B x) 0

lemma put_split (x : Pt m) (i : Pair) : C.put x i = C.put x 0 + C.inc i := by
  ext j
  by_cases h : j = C.i
  · simp [put,inc,h,C.ne]
  simp [put,inc,h]
  split <;> simp

lemma put_add (h : A.Separate C) (x : Pt m) (i z : Pair) :
    C.put (x+A.inc z) i = C.put x i + A.inc z := by
  ext j
  by_cases hi : j = C.i
  · simp [put,inc,hi,h.1.symm,h.2.2.1.symm]
  by_cases hj : j = C.j
  · simp [put,inc,hj,h.2.1.symm,h.2.2.2.symm]
  simp [put,hi,hj]

lemma triple_average (hab : A.Separate B) (hac : A.Separate C) (hbc : B.Separate C)
    (f : Pt m → ℂ) :
    cavg V.box.sites f = cavg V.box.sites fun x =>
      cavg (A.window V) fun z => cavg (B.window V) fun y => cavg (C.window V) fun i =>
        f (A.foot B C x + A.inc z + B.inc y + C.inc i) := by
  rw [C.replace V f,A.pair_average B V hab (fun x => cavg _ _)]
  iterate 4 (apply cavg.congr; intro _ _)
  rw [C.put_split,B.put_add C hbc,A.put_add C hac,foot]

lemma read_three (hab : A.Separate B) (hac : A.Separate C) (hbc : B.Separate C)
    {U : Fin n → ℕ} (f : Block n → Block n → Block n → ℝ) :
    avg (choices m U) (fun V => f (C.gather V) (A.gather V) (B.gather V)) =
      avg (columns U) (fun Y => avg (columns U) fun W => avg (columns U) (f Y W)) := by
  rw [C.slopes_replace U]
  simp only [A.untouched C hac,B.untouched C hbc,C.written]
  rw [avg.commute]
  exact avg.congr fun _ _ => A.read_blocks B hab U _

lemma six (hd : m = 32) : ∃ A B C : Axes m, A.Separate B ∧ A.Separate C ∧ B.Separate C := by
  subst m
  exact ⟨⟨0,1,by decide⟩,⟨2,3,by decide⟩,⟨4,5,by decide⟩,by unfold Separate; decide⟩

end Axes

end DG
end FourTerm
