module

public import FourTermBound.DVDNEscape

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

variable {A : Chart p w U}

namespace Chart
variable (A : Chart p w U) {q : ℕ}

def chosen (j : Fin (width p)) : Option (Fin A.total) :=
  some (Fin.castAdd A.actual (A.far j))

lemma chosen_inj : Function.Injective A.chosen := by
  intro j k h
  have he := congrArg Fin.val (Option.some.inj h)
  change (A.far j).val = (A.far k).val at he
  rw [A.far_index,A.far_index] at he
  omega

def residue (q : ℕ) (u : Inputs A) : DQ.Random.Table q I.n (width p) :=
  fun i j => ((u.1 i (A.chosen j)+u.2 i (A.chosen j) : ℤ) : ZMod q)

lemma residue_eq (q : ℕ) (L : Drawn A) :
    DQ.Random.linear L.raw q A.far = A.residue q L.R.inputs := rfl

variable [NeZero q]

def shift (V : DQ.Random.Table q I.n (width p)) : Seed A :=
  fun i k => ((Function.extend A.chosen (V i) 0 k).val : ℤ)

lemma shifts (V : DQ.Random.Table q I.n (width p)) (i : Fin I.n)
    (k : Option (Fin A.total)) : 0 ≤ A.shift V i k ∧ A.shift V i k ≤ q :=
  ⟨Int.natCast_nonneg _,Int.ofNat_le.mpr (ZMod.val_lt _).le⟩

lemma shifted (V : DQ.Random.Table q I.n (width p)) (u : Inputs A) :
    A.residue q (A.trans (A.shift V) u) = A.residue q u + V := by
  funext i j
  simp only [residue,trans,shift,Pi.add_apply,A.chosen_inj.extend_apply,
    Int.cast_add,Int.cast_natCast,ZMod.natCast_zmod_val]
  ring

end Chart
end DN
end FourTerm
