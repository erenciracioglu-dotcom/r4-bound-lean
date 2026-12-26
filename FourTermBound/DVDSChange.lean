module

public import FourTermBound.DVDSRescale

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DT CX
namespace DS

variable {a b : ℕ} {r : ℝ}

variable {m k p q : ℕ}

lemma change_append (u v x : Vec a) (u' v' x' : Vec b) :
    change (Fin.append u u') (Fin.append v v') (Fin.append x x') =
      Fin.append (change u v x) (change u' v' x') := by
  funext i
  cases i using Fin.addCases with
  | left i => simp only [change,Fin.append_left]
  | right i => simp only [change,Fin.append_right]

lemma change_id (x : Vec a) : change 0 1 x = x := by
  funext i
  simp [change]

lemma change_param (J : DN.LongSlice p q a) (x : Vec a) :
    change J.left J.width x = J.param x := rfl

def Factor.compose (Q : Factor a m k) (u v : Vec a) : Factor a m k where
  X j := rescale (Q.X j) u v
  Z j := rescale (Q.Z j) u v
  affine j := rescale_zero (Q.affine j) u v

theorem Factor.compose_eval (Q : Factor a m k) (u v x : Vec a) :
    (Q.compose u v).eval x = Q.eval (change u v x) := by
  apply Prod.ext <;> funext i <;> exact rescale_eval _ _ _ _

/-- Number of long real inputs besides the spatial block. -/
def rest (p a : ℕ) := freeCols p + 2*a*realPairs p

lemma rest_size (p a n u : ℕ) : rest p a ≤ vars p n a u := by
  rw [rest,vars]
  omega

end DS
end FourTerm
