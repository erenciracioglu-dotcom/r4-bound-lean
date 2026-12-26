module

public import FourTermBound.DVNullRows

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

lemma grad_extra (Q : Polynomial m s n) (r : Pt m) (u : Pt s) (v : Pt n) :
    grad Q r u v = grad Q r 0 0 + combine (extra Q) (Sum.elim u v) := by
  ext i
  simp only [grad,Fintype.sum_sum_type,args,Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,
    zero_mul,sum_const_zero,add_zero,combine,extra,Pi.add_apply,mul_comm (Q.hessian _ _)]
  ring

lemma combine_column (T : Fin m → Pt n) (x : Pt n) :
    combine (column T) x = linear T x := by
  ext i
  exact sum_congr rfl fun j _ => mul_comm _ _

def base (D : System j s n a d k) (t : Pt D.m) := D.base + times D.h t

def tangent (D : System j s n a d k) (t : Pt D.m) (l : Fin (a+k)) :=
  grad (forms D l) (base D t) 0 0

lemma Vanish.tangent {x : Pt D.m} (h : Vanish q (tests W) x) (l : Fin (a+k))
    (i : Pt j) (u : Pt s) (v : Pt n) (t : Pt D.m) :
    (q:ℤ) ∣ pairing x (grad (forms D l) (W.param i u v t) u v) - pairing x (CY.tangent D t l) := by
  let z := i - D.site (base D t) u v
  have hp : W.param i u v t = base D t + linear W.T z := rfl
  rw [hp,grad_step,grad_extra (forms D l) (base D t) u v,CY.tangent]
  rw [pairing_comm,pairing_add,pairing_add,pairing_comm (grad _ _ _ _),
    add_assoc,add_sub_cancel_left]
  apply dvd_add
  · rw [pairing_combine]
    apply dvd_sum
    intro b _
    rw [pairing_comm]
    exact dvd_mul_of_dvd_right (h (.inr (.inr (l,.inl b)))) _
  · rw [pairing_comm]
    change (q:ℤ) ∣ polar (top (forms D l)) x (linear W.T z)
    rw [polar_comm,← combine_column,polar_combine]
    apply dvd_sum
    intro b _
    rw [polar_comm]
    exact dvd_mul_of_dvd_right (h (.inr (.inr (l,.inr b)))) _

lemma tangent_shift (D : System j s n a d k) (t x y : Pt D.m) (l : Fin (a+k)) :
    pairing (times D.h y) (tangent D (t+x) l) =
      pairing (times D.h y) (tangent D t l) +
        ((D.h^2:ℕ):ℤ) * polar (top (forms D l)) x y := by
  rw [tangent,tangent,base,times_add,← add_assoc,grad_step,base,pairing_comm,pairing_add,
    pairing_comm (grad _ _ _ _),pairing_comm (linear _ _)]
  congr 1
  change polar _ (times D.h y) (times D.h x) = _
  rw [polar_times,polar_comm,polar_times,Nat.cast_pow,sq,mul_assoc]

def slope (D : System j s n a d k) (q : ℕ) (V : Fin m → Pt D.m) (t : Pt D.m)
    (l : Fin (a+k)) : Pt m :=
  rems q fun b => pairing (times D.h (V b)) (tangent D t l)

lemma slope_periodic (D : System j s n a d k) (V : Fin m → Pt D.m)
    (t w : Pt D.m) (h : Matches q t w) :
    slope D q V t = slope D q V w := by
  funext l
  apply (matches_iff _ _ _).mp
  intro b
  dsimp only
  rw [pairing_comm,pairing_comm (times D.h (V b))]
  apply pairing_mod
  apply grad_match
  apply Matches.add (Matches.same _ _)
  exact fun i => by
    rw [times,times,← mul_sub]
    exact dvd_mul_of_dvd_right (h i) _

end CY
end FourTerm
