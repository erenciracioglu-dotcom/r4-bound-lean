module

public import FourTermBound.DVTileTame
public import FourTermBound.DVReindex

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DG.Tile
variable {n k d m : ℕ} {b r L s t : ℝ} {u v y z : Vec d}
  {x x' : Vec (d+d)} {p q : Pt d}

variable {W R : Vec d → ℝ} {P : Pulse}

variable (Q : Quad d)

variable {U : Pt m → Vec d} (ha : ∀ i, Affine (fun x => U x i))

include ha in
lemma slope_affine (i : Fin d) : Affine (fun x => slope Q (U x) i) :=
  (((Affine.const (Q.l i)).add (Affine.sum univ _ fun j => (ha j).mul_left (mat Q i j))).add
    (Affine.sum univ _ fun j => (ha j).mul_left (mat Q j i))).mul_left _

include ha in
lemma center_quad : Quadratic (fun x => center Q (U x)) := by
  have hh : Quadratic (fun x => corr Q (U x)) := by
    exact Quadratic.sum univ _ fun i => Quadratic.sum univ _ fun j =>
      ((ha i).mul_left (mat Q i j)).product (ha j)
  have hg : Quadratic (fun x => inner (U x) (slope Q (U x))) :=
    Quadratic.sum univ _ fun i => (ha i).product (slope_affine Q ha i)
  simpa only [neg_one_mul,sub_eq_add_neg,center] using
    ((Quadratic.const Q.c).add (hh.mul_left (-1))).add (hg.mul_left (-1))

def orbit (ha : ∀ i, Affine (fun x => U x i)) : Orbit m (d+d) 1 where
  X x := Fin.append (U x) (slope Q (U x))
  Z x _ := center Q (U x)
  aff i := by
    cases i using Fin.addCases
    · simpa only [Fin.append_left] using ha _
    · simpa only [Fin.append_right] using slope_affine Q ha _
  quad _ := center_quad Q ha

lemma evaluate (P : Pulse) (h : Window W b) (x : Pt m) :
    (orbit Q ha).test (test (corr Q) P h) x =
      read W (corr Q) P (U x) (slope Q (U x)) (center Q (U x)) := by
  have hx (u v : Vec d) : fst (Fin.append u v) = u := funext fun i => Fin.append_left _ _ i
  have hy (u v : Vec d) : snd (Fin.append u v) = v := funext fun i => Fin.append_right _ _ i
  simp only [Orbit.test,test,orbit,hx,hy]

lemma at_index (P : Pulse) (h : Window W b) (x : Pt m)
    (hp : W (U x-asReal p) ≠ 0) :
    (orbit Q ha).test (test (corr Q) P h) x =
      W (U x-asReal p) * P.read (Q.eval p) := by
  rw [evaluate,chosen _ _ h hp,part,on_phase,integral,P.period]

lemma outside (P : Pulse) (h : Window W b) (x : Pt m)
    (hp : ∀ p, W (U x-asReal p) = 0) :
    (orbit Q ha).test (test (corr Q) P h) x = 0 := by
  rw [evaluate,read,dite_eq_right]
  exact fun ⟨p,hh⟩ => hh (hp p)

end DG.Tile
end FourTerm
