module

public import FourTermBound.DVGroup
public import FourTermBound.DVWave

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

def fst (x : Vec (d+d)) : Vec d := fun i => x (Fin.castAdd d i)
def snd (x : Vec (d+d)) : Vec d := fun i => x (Fin.natAdd d i)
def head (p : Pt (d+d)) : Pt d := fun i => p (Fin.castAdd d i)
def tail (p : Pt (d+d)) : Pt d := fun i => p (Fin.natAdd d i)

def inner (u v : Vec d) := ∑ i, u i * v i

lemma inner_comm (u v : Vec d) : inner u v = inner v u :=
  sum_congr rfl fun _ _ => mul_comm _ _

lemma inner_add (u v y : Vec d) : inner (u+v) y = inner u y + inner v y := by
  simp only [inner,Pi.add_apply,add_mul,sum_add_distrib]

lemma inner_plus (u v y : Vec d) : inner u (v+y) = inner u v + inner u y := by
  simp only [inner,Pi.add_apply,mul_add,sum_add_distrib]

lemma inner_int (p q : Pt d) : inner (asReal p) (asReal q) = ((∑ i, p i * q i : ℤ):ℝ) := by
  simp [inner,asReal]

def omega (d : ℕ) (_ : Fin 1) (i j : Fin (d+d)) : ℤ :=
  Fin.addCases (fun a : Fin d => if j = Fin.natAdd d a then -1 else 0)
    (fun a : Fin d => if j = Fin.castAdd d a then 1 else 0) i

lemma cross_sum (x y : Vec (d+d)) (j : Fin 1) :
    ∑ i, ∑ l, (omega d j i l:ℝ)*x i*y l =
      inner (snd x) (fst y) - inner (fst x) (snd y) := by
  rw [Fin.sum_univ_add]
  simp [-Fin.natAdd_eq_addNat,omega,ite_mul,inner,fst,snd,sum_neg_distrib,sub_eq_neg_add]

def law (d : ℕ) : Law (d+d) 1 where
  Ω := omega d
  alternating x j := by rw [cross_sum,inner_comm,sub_self]

lemma law_size (j : Fin 1) (a c : Fin (d+d)) : |((law d).Ω j a c:ℝ)| ≤ 1 := by
  cases a using Fin.addCases <;> simp [-Fin.natAdd_eq_addNat,law,omega] <;> split <;> norm_num

lemma at_cross (x y : Vec (d+d)) :
    (law d).cross x y 0 = inner (snd x) (fst y) - inner (fst x) (snd y) :=
  cross_sum x y 0

end DG.Tile
end FourTerm
