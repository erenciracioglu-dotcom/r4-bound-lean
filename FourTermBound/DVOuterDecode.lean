module

public import FourTermBound.DVOuterList

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local MeasureTheory
attribute [local irreducible] B P T rank E
namespace DT
variable {p d m k C : ℕ} {w t δ : ℝ} {I : Box} {U : Fiber I d} {S : Setup p w U m k}
    {O : Outputs S} {M : Modular O} {f : Pt I.n → ℝ}

open CX

variable {R : RealSection O}

namespace Outer
variable (D : Outer R M)

def center (m k n : ℕ) (j : Fin k) := ix m k n (.inr (.inl j))

theorem unlist (e : Fixed M) (z : Vec R.ℓ) (h : Vec (total m k (outside S)))
    (hh : ∀ i, (D.extra i).H = 0 → h i = 0) :
    D.decode e (values D.extra z + h) =
      R.sample M e z (fun j => h (center m k (outside S) j)) := by
  have hx (j : Fin m) : h (ix _ _ _ (.inl j)) = 0 := by
    apply hh
    rw [D.entry_eq]
    exact (D.X j).affine_front (D.affine j)
  have hm (j : Fin k) (l : Fin (outside S)) :
      h (ix _ _ _ (.inr (.inr (j,l)))) = 0 := by
    apply hh
    rw [D.entry_eq]
    rfl
  have he : D.readX e (values D.extra z+h) = (R.leftAt M e z).1 := by
    rw [D.matchX]
    funext j
    simp only [readX,Pi.add_apply,values,D.entry_eq,hx,add_zero]
    exact ((D.X j).separate_affine (D.affine j) z (D.args e)).symm
  have hz : D.readZ e (values D.extra z+h) = (R.leftAt M e z).2 +
      fun j => h (center m k (outside S) j) := by
    rw [D.matchZ]
    funext j
    simp only [readZ,Pi.add_apply,values,D.entry_eq,hm,add_zero,center,entry,Sum.elim_inr,
      Sum.elim_inl]
    rw [(D.Z j).separate]
    ring
  rw [decode,he,hz,RealSection.sample_eq,← move_left]
  rfl

def listed (A : RealOutputs R) : Listed R M where
  b := total m k (outside S)
  bound := by
    apply (count m k (outside S)).trans
    simp only [outside,Nat.add_assoc,le_refl]
  size := A.size
  uniform := A.uniform
  primary := A.primary
  extra := D.extra
  out := A.out
  pairs := A.pairs
  small j := D.entry_small _
  central := center m k (outside S)
  decode := D.decode
  measurable e := (D.read_cont e).measurable
  unit := D.read_cap
  shift := D.unlist

end Outer
end DT
end FourTerm
