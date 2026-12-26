module

public import FourTermBound.DVDGProfileLip
public import FourTermBound.DVMenuGrid
public import FourTermBound.DVDGSeparable

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing DD DH
open scoped ComplexConjugate
namespace DG.Profile
variable {n d k : ℕ} {b L r : ℝ} {G : Law d 1} {F : Test d k} {T : Vec d → ℂ}
  {a x y : Vec d} {u : Pt k} {g : Orbit n d k}

open DN.Menu DQ

lemma count (hl : 100 ≤ L) (d : ℕ) :
    ((DQ.cube d (pieces L)).card:ℝ) ≤ exp (d*(101*L)) := by
  rw [cube_card,Nat.cast_pow,exp_nat_mul]
  apply pow_le_pow_left₀ (by positivity)
  apply (Nat.ceil_lt_add_one (exp_pos (100*L)).le).le.trans
  rw [show 101*L = 100*L+L by ring,exp_add]
  linarith only [one_le_exp (show 0 ≤ 100*L by linarith only [hl]),
    mul_le_mul_of_nonneg_left (add_one_le_exp L) (exp_pos (100*L)).le,
    mul_le_mul_of_nonneg_left hl (exp_pos (100*L)).le]

lemma mesh (ht : DJ.Mode F b u T) (hg : LowLaw G L) (hw : Covariant G T)
    (hb : b ≤ L) (hl : 100 ≤ L) (ha : Bounded a 1) (x : Vec d) :
    ∃ i ∈ DQ.cube d (pieces L), ∀ y : Vec d,
      ‖kernel G T a (x+y)-kernel G T a (point L i+y)‖ ≤ exp (-L) := by
  obtain ⟨p,hp⟩ := floor_reduce x
  refine ⟨snap L (x+asReal p),snap_mem hl (fun i => (hp i).trans
    (one_le_exp (by linarith only [hl]))),fun y => ?_⟩
  rw [← period hw a (x+y) p,add_right_comm x y]
  apply (variation ht hg hw hb hl ha (exp_pos (-(20*L))).le
    (exp_le_one_iff.mpr (by linarith only [hl])) (by
      rw [add_sub_add_right_eq_sub]; exact snap_error L _)).trans
  rw [← exp_add,exp_le_exp]
  linarith only [hl]

end DG.Profile
end FourTerm
