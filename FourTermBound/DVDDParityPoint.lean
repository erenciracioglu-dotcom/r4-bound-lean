module

public import FourTermBound.DVDDIntLift

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing
namespace DD
variable {d k m n f q D N : ℕ} {b r L B : ℝ} {I J : Box} {u : Pt k}
  {x y : Vec d} {G : Law d 1} {T : Vec d → ℂ}

open DH DI.Sample
variable {X : Line J.n d} {Z : Pt J.n → ℝ} {φ : Vec d → ℂ}

namespace Binary
variable {s : ℝ} {t : Pt m} {p : Pt d}

def choose_bit (s : ℝ) (u : ZMod 2) : ℤ :=
  ↑u.val + 2*⌊(s-u.val)/2⌋

lemma residue (s : ℝ) (u : ZMod 2) : (choose_bit s u : ZMod 2) = u := by
  simp only [choose_bit,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,
    ZMod.natCast_zmod_val,show (2:ZMod 2) = 0 by decide,zero_mul,add_zero]

lemma distance (s : ℝ) (u : ZMod 2) : |s - choose_bit s u| ≤ 4 := by
  simp only [choose_bit,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast]
  rw [abs_le]
  constructor <;> linarith only [Int.floor_le ((s-u.val)/2), Int.lt_floor_add_one ((s-u.val)/2)]

theorem all_bits (J : Box) (X : Line J.n d) (z : Bits (J.n+d)) :
    ∃ x, fits J X x 4 ∧ bits x = z := by
  let t : Pt J.n := fun i => (z (Fin.castAdd d i)).val
  let p : Pt d := fun j => choose_bit (X t j) (z (Fin.natAdd J.n j))
  refine ⟨Fin.append t p,fits_append.mpr ⟨?_,fun j => distance _ _⟩,?_⟩
  · intro i
    dsimp only [t]
    rw [Int.cast_natCast,Nat.abs_cast]
    have he : (z (Fin.castAdd d i)).val < 2 := ZMod.val_lt _
    have ha := J.pos i
    exact_mod_cast (show (z (Fin.castAdd d i)).val ≤ 4*J.H i by omega)
  ext i
  cases i using Fin.addCases <;> simp [bits,t,p,residue]

end Binary

end DD
end FourTerm
