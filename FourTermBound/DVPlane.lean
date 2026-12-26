module

public import FourTermBound.DVTangent
public import FourTermBound.DVPolarSum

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

def pieces (D : System j s n a d k) (l : Fin (a+k)) := top (forms D l)

structure Plane (W : Inverse D) (q : ℕ) (V : Fin m → Pt D.m) : Prop where
  silent : ∀ b, Vanish q (tests W) (V b)
  zero : ∀ l b, (q:ℤ) ∣ value (pieces D l) (V b)
  perp : ∀ l b b', b ≠ b' → (q:ℤ) ∣ polar (pieces D l) (V b) (V b')

lemma joint_eval (W : Inverse D) (i : Pt j) (u : Pt s) (v : Pt n) (t : Pt D.m) (l : Fin (a+k)) :
    W.joint i u v t l = (forms D l).eval (args (W.param i u v t) u v) := by
  refine Fin.addCases (fun r => ?_) (fun r => ?_) l
  · rw [Inverse.joint,forms,Fin.append_left,Fin.append_left]; rfl
  · rw [Inverse.joint,forms,Fin.append_right,Fin.append_right]; rfl

namespace Plane
variable {V : Fin m → Pt D.m} (H : Plane W q V)
include H

lemma flat (l : Fin (a+k)) (c : Pt m) : (q:ℤ) ∣ value (pieces D l) (times D.h (combine V c)) := by
  rw [value_times]
  exact dvd_mul_of_dvd_right (value_zero_span _ _ (H.zero l) (H.perp l) _) _

lemma fixed (i : Pt j) (u : Pt s) (v : Pt n) (t : Pt D.m) (c : Pt m) :
    Matches q (W.first i u v (t+combine V c)) (W.first i u v t) := by
  have ht := Vanish.combine H.silent c
  apply Matches.trans _ ((ht.times D.h).horizontal (W.param i u v t) u v)
  exact fun l => (D.X l).mod_eval (args_mod (ht.param i u v t) (Matches.same _ _) (Matches.same _ _))

lemma stable (t : Pt D.m) (c : Pt m) :
    slope D q V (t+combine V c) = slope D q V t := by
  funext l
  apply (matches_iff _ _ _).mp
  intro b
  dsimp only
  rw [tangent_shift,add_sub_cancel_left,polar_combine]
  apply dvd_mul_of_dvd_right
  apply dvd_sum
  intro j _
  apply dvd_mul_of_dvd_right
  by_cases h : j = b
  · subst j
    rw [polar_self]
    exact dvd_mul_of_dvd_right (H.zero l b) _
  exact H.perp _ _ _ h

lemma change (i : Pt j) (u : Pt s) (v : Pt n) (t : Pt D.m) (c : Pt m) :
    Matches q (W.joint i u v (t+combine V c)) (W.joint i u v t + linear (slope D q V t) c) := by
  intro l
  rw [Pi.add_apply,joint_eval,joint_eval]
  have ht := Vanish.combine H.silent c
  have he := (forms D l).mod_eval (args_mod (ht.param i u v t) (Matches.same q u) (Matches.same q v))
  rw [eval_step] at he
  have hc : (q:ℤ) ∣ pairing (times D.h (combine V c)) (tangent D t l) -
      linear (slope D q V t) c l := by
    rw [pairing_times,pairing_combine,mul_sum]
    change (q:ℤ) ∣ _ - pairing (slope D q V t l) c
    rw [pairing_comm (slope D q V t l),pairing]
    apply mod_sum
    intro b
    rw [mul_left_comm,← pairing_times]
    exact mod_mul (by simp) ((match_rems q
      (fun b => pairing (times D.h (V b)) (tangent D t l))).symm b)
  have hs := dvd_add ((ht.times D.h).tangent l i u v t) hc
  rw [sub_add_sub_cancel] at hs
  have hh := dvd_add he (dvd_add hs (H.flat l c))
  unfold pieces at hh
  convert hh using 1
  ring

def directions (H : Plane W q V) : Directions W q m where
  step := combine V
  J := slope D q V
  periodic := slope_periodic D V
  stable := H.stable
  fixed := H.fixed
  change := H.change

end Plane
end CY
end FourTerm
