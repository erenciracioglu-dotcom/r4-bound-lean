module

public import FourTermBound.DVTilePhase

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

def mat (i j : Fin d) := Int.fract (Q.q i j)
def form2 (u v : Vec d) := ∑ i, ∑ j, mat Q i j * u i * v j
def corr (u : Vec d) := form2 Q u u
def slope (u : Vec d) : Vec d := fun i =>
  (-1/2:ℝ) * (Q.l i + (∑ j, mat Q i j * u j) + ∑ j, mat Q j i * u j)
def center (u : Vec d) := Q.c - corr Q u - inner u (slope Q u)

lemma expand (u v : Vec d) :
    corr Q (u-v) = corr Q u - form2 Q u v - form2 Q v u + corr Q v := by
  simp only [corr,form2,Pi.sub_apply,mul_sub,sub_mul,sum_sub_distrib]
  ring

lemma slope_eq (u v : Vec d) :
    (-2)*inner v (slope Q u) = inner Q.l v + form2 Q v u + form2 Q u v := by
  unfold inner form2
  rw [sum_comm (f:=fun i j => mat Q i j*u i*v j)]
  rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold slope
  rw [← mul_assoc,show -2*v i * ((-1/2:ℝ) * (Q.l i + (∑ j, mat Q i j * u j) + ∑ j, mat Q j i * u j)) =
    Q.l i*v i + (∑ j, mat Q i j*u j)*v i + (∑ j, mat Q j i*u j)*v i by ring]
  rw [sum_mul,sum_mul]
  congr 1
  congr 1
  exact sum_congr rfl fun _ _ => by ring

lemma on_phase (u : Vec d) (p : Pt d) :
    phase (corr Q) u (slope Q u) (center Q u) p =
      Q.c + inner Q.l (asReal p) + corr Q (asReal p) := by
  rw [phase,center,expand]
  linarith only [slope_eq Q u (asReal p)]

def debt (p : Pt d) := ∑ i, ∑ j, ⌊Q.q i j⌋*p i*p j

lemma integral (p : Pt d) :
    Q.eval p = Q.c + inner Q.l (asReal p) + corr Q (asReal p) + (debt Q p:ℝ) := by
  rw [Quad.eval]
  simp only [inner,asReal,corr,form2,mat,Int.fract,debt,Int.cast_sum,Int.cast_mul,
    sub_mul,sum_sub_distrib]
  ring

end DG.Tile
end FourTerm
