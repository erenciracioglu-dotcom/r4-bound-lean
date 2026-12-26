module

public import FourTermBound.DVDEForms
public import FourTermBound.DVDETorus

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

namespace Torus
variable {α : Type} {s : Finset α} {X : α → Vec m} {f : α → ℝ} {z w : Vec m}

variable {P P' : Progressions n} {w₀ : ℂ} {g : Pt n → ℂ}

variable {T : Forms n}

def index (T : Forms n) : Fin T.card ≃ T :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm

def read (T : Forms n) (z : Pt n) : Vec T.card := fun i => (index T i).val z

lemma read_affine (ht : LinearForms T) : Phase.Coordinates (read T) :=
  fun i => ht _ (index T i).property

lemma read_close {z w : Pt n} (h : dist (read T z) (read T w) ≤ r) :
    Together T r z w := by
  intro f hf
  obtain ⟨i,hi⟩ := (index T).surjective ⟨f,hf⟩
  have he := (dist_coord (read T z) (read T w) i).trans h
  simp only [read,hi,residual] at he
  exact ⟨_,Times.int _,he⟩

def slopes (T : Forms n) : Pt T.card →+ Vec n where
  toFun p i := rowValue p (read T (axis i)) - rowValue p (read T 0)
  map_zero' := by ext; simp [rowValue]
  map_add' p q := by
    ext i
    simp only [rowValue,Pi.add_apply,Int.cast_add,add_mul,sum_add_distrib]
    ring

lemma read_row (ht : LinearForms T) (p : Pt T.card) :
    (fun z => rowValue p (read T z)) =
      form (rowValue p (read T 0)) (slopes T p) := by
  obtain ⟨c,u,hu⟩ := (read_affine ht).row p
  have hh (x : Pt n) : rowValue p (read T x) = form c u x := congrFun hu x
  have ha : rowValue p (read T 0) = c := by simp [hh,form]
  have hs : slopes T p = u := by
    ext i
    change rowValue p (read T (axis i)) - rowValue p (read T 0) = u i
    rw [ha,hh]
    simp [form,axis,Pi.single_apply,mul_ite]
  rw [hs,ha]
  exact hu

end Torus

end DE
end FourTerm
