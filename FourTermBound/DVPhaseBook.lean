module

public import FourTermBound.DVPhasePair

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace Phase
variable {n k m d q : ℕ} {J : Box} {V : Progressions J.n} {b c L r : ℝ}
  {f : Pt J.n → ℝ} {a : Vec J.n} {i : Fin J.n}

variable {t : ℕ} {B : ℝ} {S : DK.Frame t}
  {Φ : Finset (Vec n)} {R : Finset (Pt t)}

abbrev Code (n t : ℕ) := Fin t → Option (Pt t × Vec n)

namespace Code
variable (o : Code n t)

def mat : DK.Rows t := Matrix.of fun i =>
  match o i with
  | none => (1 : DK.Rows t) i
  | some z => z.1

def free : Finset (Fin t) := univ.filter fun i => o i = none

def frame : DK.Frame t :=
  if h : o.mat.det ≠ 0 then ⟨o.mat,h,o.free⟩ else DK.Frame.start t

def value (x : Pt n) (i : Fin t) : ℝ :=
  match o i with
  | none => 0
  | some z => form 0 z.2 x

lemma affine : Coordinates o.value := by
  intro i
  unfold value
  cases o i with
  | none => exact Affine.const _
  | some z => exact ⟨_,_,rfl⟩

def encode (S : DK.Frame t) (ξ : Fin t → Vec n) : Code n t :=
  fun i => if i ∈ S.free then none else some (S.M i,ξ i)

variable {o} {ξ : Fin t → Vec n}

lemma correct (h : Signal.Selection.Uses R S) (ξ : Fin t → Vec n) :
    (encode S ξ).frame = S := by
  have hm : (encode S ξ).mat = S.M := by
    ext i j
    simp only [mat,Matrix.of_apply,encode]
    split
    · exact (congrFun (h.1 i (by assumption)) j).symm
    rfl
  have hf : (encode S ξ).free = S.free := by
    ext i
    by_cases hi : i ∈ S.free <;> simp [free,encode,hi]
  have ht : (encode S ξ).mat.det ≠ 0 := by rw [hm];exact S.det
  rw [frame,dite_eq_left ht]
  cases S
  simp only [hm,hf]

lemma at_row {i : Fin t} (hi : i ∉ S.free) (x : Pt n) :
    (encode S ξ).value x i = form 0 (ξ i) x := by
  simp [value,encode,hi]
end Code

def letters (Φ : Finset (Vec n)) (R : Finset (Pt t)) :=
  insert none ((R ×ˢ Φ).image some)

def book (Φ : Finset (Vec n)) (R : Finset (Pt t)) : Finset (Code n t) :=
  Fintype.piFinset fun _ => letters Φ R

lemma recorded {R' : Finset (Pt t)} (h : Signal.Selection.Uses R' S)
    (hr : R' ⊆ R) {ξ : Fin t → Vec n} (hξ : ∀ i, i ∉ S.free → ξ i ∈ Φ) :
    Code.encode S ξ ∈ book Φ R := by
  apply Fintype.mem_piFinset.mpr
  intro i
  rw [Code.encode,letters]
  split
  · exact mem_insert_self _ _
  next hi =>
    exact mem_insert_of_mem (mem_image.mpr
      ⟨_,mem_product.mpr ⟨hr (h.2 i hi),hξ i hi⟩,rfl⟩)

end Phase
end FourTerm
