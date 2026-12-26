module

public import FourTermBound.DVDEModeDD
public import FourTermBound.DVDEParent

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DE
variable {I : Box} {m n d k q D Q t : ℕ} {a b c u v r R L : ℝ}
  {V W : Progressions I.n} {x y : Vec I.n}

open DJ
variable {F : Test d k} {g : Orbit n d k} {j : Pt k} {T : Vec d → ℂ}
  {P P' : Progressions n}

open DD DH
open DH.ScalarPartner

def earlier (P : Progressions n) (D : ℕ) (hD : 0 < D) : Progressions n :=
  {P with step := D, positive := hD}

lemma earlier_step (he : P.step = D*q) (hd : 0 < D) (y : Pt n) :
    P.point y = (earlier P D hd).point (q • y) := by
  ext i
  simp only [Progressions.point,earlier,he,Pi.smul_apply,nsmul_eq_mul,
    Int.natCast_mul,mul_assoc]

lemma earlier_dir (g : Orbit n d k) (he : P.step = D*q) (hd : 0 < D) :
    direction (P.reindex g) = sped q (direction ((earlier P D hd).reindex g)) := by
  apply AddMonoidHom.ext
  intro y
  funext i
  change (g.X (P.point y)-g.X (P.point 0)) i =
    (g.X ((earlier P D hd).point (q • y))-g.X ((earlier P D hd).point 0)) i
  rw [earlier_step he hd,earlier_step he hd,smul_zero]

lemma earlier_phase (g : Orbit n d k) (j : Pt k) (he : P.step = D*q) (hd : 0 < D) :
    center (P.reindex g) j = fun y => center ((earlier P D hd).reindex g) j (q • y) := by
  funext y
  simp only [center,Progressions.reindex,earlier_step he hd]

def previous (he : P.step = D*q) (hd : 0 < D) (hq : 0 < q)
    (hc : (q:ℝ) ≤ exp r) (hr : 0 ≤ r) (C : Record P F g j L) :
    Record (earlier P D hd) F g j (2*r+L) := by
  unfold Record at C
  rw [earlier_dir g he hd,earlier_phase g j he hd] at C
  exact from_child (I:=P.box) (center_poly _ _) hq hc hr C

end DE
end FourTerm
