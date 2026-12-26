module

public import FourTermBound.DVDNWindow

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

namespace Chart
variable (A : Chart p w U)

/-- Physical labels in order. The first n and the extra 32 are
the spatial kernel. The following block is free and paired long
variables, then come the two groups of actual labels. -/
def first (i : Fin I.n) : Fin A.total :=
  Fin.castAdd A.actual (Fin.castAdd (DS.rest p A.a) (Fin.castAdd 32 i))

def extra (i : Fin 32) : Fin A.total :=
  Fin.castAdd A.actual (Fin.castAdd (DS.rest p A.a) (Fin.natAdd I.n i))

def paired (i : Fin (DS.rest p A.a)) : Fin A.total :=
  Fin.castAdd A.actual (Fin.natAdd (I.n+32) i)

def short (i : Fin A.actual) : Fin A.total := Fin.natAdd A.longs i

lemma first_side (i : Fin I.n) : A.sides (A.first i) = T p := A.sides_long _
lemma extra_side (i : Fin 32) : A.sides (A.extra i) = T p := A.sides_long _
lemma paired_side (i : Fin (DS.rest p A.a)) : A.sides (A.paired i) = T p := A.sides_long _

lemma first_idx (i : Fin I.n) : (A.first i).val = i.val := rfl
lemma extra_idx (i : Fin 32) : (A.extra i).val = I.n+i.val := rfl
lemma paired_idx (i : Fin (DS.rest p A.a)) :
    (A.paired i).val = I.n+32+i.val := rfl
lemma short_idx (i : Fin A.actual) : (A.short i).val = A.longs+i.val := rfl

lemma sum_parts {α : Type} [AddCommMonoid α] (g : Fin A.total → α) :
    ∑ j, g j = ((∑ j, g (A.first j)) + ∑ j, g (A.extra j)) +
      ((∑ j, g (A.paired j)) + ∑ j, g (A.short j)) := by
  unfold total longs at g ⊢
  rw [Fin.sum_univ_add,Fin.sum_univ_add,Fin.sum_univ_add,add_assoc]
  rfl

lemma total_pos : 0 < A.total := by rw [total,longs];omega

end Chart
end DN
end FourTerm
