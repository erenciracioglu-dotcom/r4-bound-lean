module

public import FourTermBound.DVPlane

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

variable {V Y : Fin m → Pt D.m}

def cross (D : System j s n a d k) (V Y : Fin m → Pt D.m) (i : Fin m) : Pt (a+k) :=
  fun l => polar (pieces D l) (Y i) (V i)

def Off (D : System j s n a d k) (q : ℕ) (V Y : Fin m → Pt D.m) :=
  ∀ l i j, i ≠ j → (q:ℤ) ∣ polar (pieces D l) (Y i) (V j)

lemma Off.diag {b : ℕ} (h : Off D q V Y) (I : Fin b ↪ Fin m)
    (c : Pt b) (i : Fin b) (l : Fin (a+k)) :
    (q:ℤ) ∣ polar (pieces D l) (combine (fun j => Y (I j)) c) (V (I i)) -
      c i * cross D V Y (I i) l := by
  rw [polar_combine,cross,← add_sum_erase _ _ (mem_univ i),add_sub_cancel_left]
  exact dvd_sum fun j hj => dvd_mul_of_dvd_right
    (h l _ _ (I.injective.ne (mem_erase.mp hj).1)) _

lemma slope_change {b : ℕ} (h : Off D q V Y) (I : Fin b ↪ Fin m)
    (c : Pt b) (t : Pt D.m) (i : Fin b) :
    Matches q (column (slope D q V (t + combine (fun j => Y (I j)) c)) (I i))
      (column (slope D q V t) (I i) + c i • times (D.h^2) (cross D V Y (I i))) := by
  intro l
  let f (t : Pt D.m) (b : Fin m) := pairing (times D.h (V b)) (tangent D t l)
  let x := combine (fun j => Y (I j)) c
  have h₁ := match_rems q (f (t+x)) (I i)
  have h₂ := (match_rems q (f t)).symm (I i)
  change (q:ℤ) ∣ rems q (f (t+x)) (I i) -
    (rems q (f t) (I i) + c i * (((D.h^2:ℕ):ℤ) * cross D V Y (I i) l))
  have h₃ := dvd_mul_of_dvd_right (h.diag I c i l) ((D.h^2:ℕ):ℤ)
  have he : f (t+x) (I i) = f t (I i) +
      ((D.h^2:ℕ):ℤ) * polar (pieces D l) x (V (I i)) := tangent_shift _ _ _ _ _
  have hu := dvd_add h₁ (dvd_add h₂ h₃)
  rw [he] at hu
  convert hu using 1
  unfold x
  ring

def Plane.diagonal (H : Plane W (p^e) V) (h : Off D (p^e) V Y) (b : ℕ) :
    Diagonal H.directions (cross D V Y) b where
  move I c := combine (fun j => Y (I j)) c
  change := slope_change h

end CY
end FourTerm
