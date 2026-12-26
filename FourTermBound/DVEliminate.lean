module

public import FourTermBound.DVPivotPack
public import FourTermBound.DVAngleSum

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DJ
open Grid Smoothing
variable {n a l d k C : ℕ} {b : ℝ} {R : Blocks n a l} {U : Progressions n}
  {F : Test d k} {g : Orbit n d k} {N : Vec a} {M : Fin a → ℕ}

open Pack
variable {P : Pivots a k} {u c : Pt k} {ν : Vec a} {s : Pt n} {p : Pt d}
  {v : Fin k → Vec n} {z : Vec n} {r : ℝ}

def delta (P : Pivots a k) (u : Pt k) (ν : Vec a) (i : Fin a) := ν i - transpose P.A u i

def mixedFreq (P : Pivots a k) (U : Progressions n) (u : Pt k) (ν : Vec a) (i : Fin a) :=
  (P.D:ℝ)*U.step^2 * delta P u ν i

lemma Pivots.relation.project (h : P.relation u c) (w : Vec k) (L : ℝ) (i : Fin a) :
    rowValue c (fun j => rowValue (P.row j) w + L*P.ν j i) =
    P.D * (rowValue u w + L * transpose P.A u i) := by
  rw [rowValue]
  simp only [mul_add,mul_left_comm (c _:ℝ) L,sum_add_distrib,← mul_sum,h.1,h.2]
  ring

lemma Pivots.relation.y (h : P.relation u c) (R : Blocks n a l) (U : Progressions n)
    (F : Test d k) (g : Orbit n d k) (ν : Vec a) (i : Fin a) (j : Fin l)
    (s : Pt n) (p : Pt d) (v : Fin k → Vec n) (z : Vec n) :
    rowValue c (fun t => v t (R.y i j)-Pack.slope (phase R U g F (P.row t) (P.ν t) s p) (R.y i j)) -
      P.D*(z (R.y i j)-Pack.slope (phase R U g F u ν s p) (R.y i j)) =
      s (R.x i j)*mixedFreq P U u ν i +
        (rowValue c (fun t => v t (R.y i j))-P.D*z (R.y i j)) := by
  let w := response U g F s p (R.y i j)
  let L := (U.step:ℝ)^2 * s (R.x i j)
  have he (a : Pt k) (m : Vec _) :
      Pack.slope (phase R U g F a m s p) (R.y i j) = rowValue a w + L*m i := by
    rw [slope_y]
    unfold L w
    ring
  simp_rw [he]
  rw [show rowValue c (fun t => v t (R.y i j) - (rowValue (P.row t) w + L*P.ν t i)) =
    rowValue c (fun t => v t (R.y i j)) - rowValue c (fun t => rowValue (P.row t) w + L*P.ν t i)
    from char_sub _ _ _,h.project w L i]
  unfold L mixedFreq delta
  ring

lemma eliminate_cost (_hr : 100 ≤ r) (hk : (k:ℝ) ≤ r) :
    ((k:ℝ)+1)*(exp r*exp (10*r)) ≤ exp (12*r) := by
  apply le_trans (mul_le_mul_of_nonneg_right
    (show (k:ℝ)+1 ≤ exp r by linarith only [hk,add_one_le_exp r]) (by positivity))
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith only

lemma eliminate_y (hp : Spans R U F g b r P) (h : Input C b R U F N) (hr : b^10 ≤ r)
    (hc : smallRow c (exp r)) (he : P.relation u c) (ht : Tracks R U F g P r v s p)
    (hz : load U.box (z-Pack.slope (phase R U g F u ν s p)) ≤ exp (10*r))
    (i : Fin a) (j : Fin l) :
    U.len (R.y i j) * |residual (s (R.x i j)*mixedFreq P U u ν i +
      (rowValue c (fun t => v t (R.y i j))-P.D*z (R.y i j)))| ≤ exp (12*r) := by
  rw [← he.y R U F g ν i j s p v z]
  apply le_trans _ (eliminate_cost (k:=k) (h.r_size hr).1 (h.data.central.trans (h.r_size hr).2.1))
  refine angle_combination hc hp.size (Nat.cast_nonneg _) (fun j' => ht.close j' (R.y i j)) ?_
  exact (Pack.dist _ _).trans ((amp_coord U.box
    (z-Pack.slope (phase R U g F u ν s p)) (R.y i j)).trans hz)

end DJ
end FourTerm
