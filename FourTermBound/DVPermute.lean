module

public import FourTermBound.DVDerivative

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing
namespace CY
open DQ
variable {j s n a d k m p e q : ℕ} {D : System j s n a d k} {W : Inverse D}

namespace Directions
variable (R : Directions W (p^e) m) (A : Fin k → Pt a)

def cost (t : Pt D.m) := depth p e D.h (R.J t) A

def plan (hp : p.Prime) : Plan W (p^e) where
  g t := divisor p e a D.h (R.cost A t)
  A := A
  pos _ := Nat.gcd_pos_of_pos_left _ (pow_pos hp.pos _)
  divides _ := Nat.gcd_dvd_left _ _
  periodic t z ht := by simp only [cost,R.periodic t z ht]
  move := by
    intro i u v y
    let c (J : Fin (a+k) → Pt m) := (solve p e D.h J A y).choose
    let f (t : Pt D.m) := t + R.step (c (R.J t))
    have hf (t : Pt D.m) : R.J (f t) = R.J t := R.stable _ _
    refine ⟨f,fun t => by simp only [cost,hf],?_,?_⟩
    · intro t z h
      have hj : R.J t = R.J z := (hf t).symm.trans ((R.periodic _ _ h).trans (hf z))
      unfold f at h
      rw [hj] at h
      exact h.cancel
    · intro t
      have hl : Matches (p^e) (linear (R.J t) (c (R.J t)))
          (embed A (times (divisor p e a D.h (R.cost A t)) y)) :=
        (solve p e D.h (R.J t) A y).choose_spec
      have h := (R.change i u v t (c (R.J t))).trans ((Matches.same _ _).add hl)
      refine ⟨fun r => ?_,R.fixed i u v t (c (R.J t)),fun r => ?_⟩
      · simpa only [Inverse.joint,embed,Pi.add_apply,Fin.append_left,f] using h (Fin.castAdd k r)
      · simpa only [Inverse.joint,embed,Pi.add_apply,Fin.append_right,f] using h (Fin.natAdd a r)

theorem withTail (hp : p.Prime)
    (ht : Tail (cube D.m (p^e)) p a (a+(d+k)) (R.cost A)) :
    WithTail W p e := by
  refine ⟨R.plan A hp,R.cost A,fun _ => depth_le _ _ _ _ _,fun t => ?_,ht⟩
  apply Nat.le_of_dvd _ (Nat.gcd_dvd_right _ _)
  exact Nat.mul_pos (pow_pos (Nat.gcd_pos_of_pos_left _ (pow_pos hp.pos e)) _) (pow_pos hp.pos _)

end Directions
end CY
end FourTerm
