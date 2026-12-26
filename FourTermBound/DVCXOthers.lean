module

public import FourTermBound.DVCXDegree
public import FourTermBound.DVCXBounds
public import FourTermBound.DVCXHessian

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Local MeasureTheory Filter
namespace CX
variable {a b m : ℕ} {L C : ℝ}

variable {P : Fin a → Form m} {Q : Fin b → Form m} {s ε X : ℝ}

variable {i : Fin a} {z u : ℝ}

abbrev Others (i : Fin a) (b : ℕ) := {j : Fin a ⊕ Fin b // j ≠ Sum.inl i}

lemma card_others (i : Fin a) (b : ℕ) : Fintype.card (Others i b) = a+b-1 := by
  unfold Others
  rw [Fintype.card_subtype_compl (fun j : Fin a ⊕ Fin b => j = Sum.inl i)]
  simp

def other (P : Fin a → Form m) (Q : Fin b → Form m) (i : Fin a) (j : Others i b) : Form m :=
  Sum.elim P Q j.val

def key (i : Fin a) (j : Others i b) : Coefs a b :=
  Sum.elim (fun l => (basis l,0)) (fun l => (0,basis l)) j.val

lemma key_self (j : Others i b) : (key i j).1 i = 0 := by
  obtain ⟨l|l,hl⟩ := j
  · simp only [ne_eq,Sum.inl.injEq] at hl
    simp [key,basis,hl]
  simp [key]

lemma key_form (P : Fin a → Form m) (Q : Fin b → Form m) (j : Others i b) :
    pencil P Q (key i j) = (other P Q i j).H := by
  obtain ⟨l|l,hl⟩ := j <;> ext k s <;> simp [pencil,key,other,basis]

lemma key_base (P : Fin a → Form m) (Q : Fin b → Form m) (i : Fin a) :
    pencil P Q (basis i,0) = (P i).H := by
  ext k s
  simp [pencil,basis]

def column (A : Form m) (k : Fin m) (x : Vec m) := A.grad x k

abbrev Residual (P : Fin a → Form m) (Q : Fin b → Form m) (i : Fin a) (z : ℝ) :=
  Projection (fun j => column (other P Q i j)) (column (P i)) z

lemma residual_exists (P : Fin a → Form m) (Q : Fin b → Form m) (i : Fin a)
    (hz : 0 < z) : Nonempty (Residual P Q i z) :=
  projection_exists (fun j k => (other P Q i j).grad_poly k) (P i).grad_poly hz

end CX
end FourTerm
