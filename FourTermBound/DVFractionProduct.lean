module

public import FourTermBound.DVCongruence
public import FourTermBound.DVPhasePair

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing DQ
namespace Phase
variable {m n d k p q t : ℕ} {G : Law d k} {x y x' y' : Pt d} {z w : Pt k}

def merge (p q : ℕ) (x y : Pt d) := times q x + times p y

lemma merge_at (hp : 0 < p) (hq : 0 < q) (x y : Pt d) :
    frac (p*q) (merge p q x y) = frac p x + frac q y := by
  ext i
  simp only [frac,merge,times,Pi.add_apply,Nat.cast_mul,Int.cast_add,Int.cast_mul,Int.cast_natCast]
  field_simp

lemma frac_add (q : ℕ) (x y : Pt d) : frac q (x+y) = frac q x + frac q y := by
  ext i
  simp [frac,add_div]

lemma cross_at (G : Law d k) (p q : ℕ) (x y : Pt d) :
    frac (p*q) (intCross G x y) = G.cross (frac p x) (frac q y) := by
  ext i
  simp only [frac,intCross,Law.cross,Nat.cast_mul,Int.cast_sum,Int.cast_mul,div_eq_mul_inv,
    mul_inv_rev,sum_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma product_at (G : Law d k) (hp : 0 < p) (hq : 0 < q)
    (x : Pt d) (z : Pt k) (y : Pt d) (w : Pt k) :
    G.prod (DQ.pair p x z) (DQ.pair q y w) =
      DQ.pair (p*q) (merge p q x y) (merge p q z w + intCross G x y) := by
  rw [DQ.pair,DQ.pair,DQ.pair,frac_add,cross_at,merge_at hp hq,merge_at hp hq]
  rfl

lemma merge_mod (p q : ℕ) (hx : Matches t x x') (hy : Matches t y y') :
    Matches t (merge p q x y) (merge p q x' y') :=
  ((hx.mul (g:=q)).mod (dvd_mul_left _ _)).add ((hy.mul (g:=p)).mod (dvd_mul_left _ _))

lemma cross_mod (G : Law d k) (hx : Matches t x x') (hy : Matches t y y') :
    Matches t (intCross G x y) (intCross G x' y') := by
  intro l
  simp only [intCross,← sum_sub_distrib]
  refine dvd_sum fun i _ => dvd_sum fun j _ => ?_
  rw [show G.Ω l i j * x i * y j - G.Ω l i j * x' i * y' j =
    G.Ω l i j * (x i - x' i) * y j + G.Ω l i j * x' i * (y j - y' j) by ring]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hx i) _) _)
    (dvd_mul_of_dvd_right (hy j) _)

end Phase
end FourTerm
