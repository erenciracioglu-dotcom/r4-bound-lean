module

public import FourTermBound.DVLawMotion

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DN
namespace Sheet
open DQ.Random
variable {q n l a t : ℕ}

abbrev Key (a n l : ℕ) := Fin a × Fin n × Fin l

def read (X : Cube q a n l) (i : Key a n l) := X i.1 i.2.1 i.2.2

def put (X : Cube q a n l) (i : Key a n l) (v : ZMod q) : Cube q a n l :=
  fun r j k => if (r,j,k) = i then v else X r j k

def add (X V : Cube q a n l) (s : Finset (Key a n l)) : Cube q a n l :=
  fun r j k => if (r,j,k) ∈ s then X r j k + V r j k else X r j k

lemma insert_eq (X V : Cube q a n l) {s : Finset (Key a n l)} {i : Key a n l}
    (hi : i ∉ s) (v : ZMod q) :
    add (put X i v) V (insert i s) = add (put X i (v + read V i)) V s := by
  funext r j k
  by_cases he : (r,j,k) = i
  · subst i;simp [add,put,hi,read]
  simp [add,put,he]

lemma add_all (X V : Cube q a n l) : add X V univ = X + V := by
  funext i j k
  simp [add]

lemma add_empty (X V : Cube q a n l) : add X V ∅ = X := by
  funext i j k
  simp [add]

end Sheet
end DN
end FourTerm
