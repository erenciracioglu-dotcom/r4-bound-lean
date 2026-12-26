module

public import FourTermBound.DVMonoOrbit
public import FourTermBound.DVGroupMove

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DI.Sample DN DN.Menu DN.Parts DQ
namespace DH
variable {I J : Box} {m n d k q M N D : ℕ} {b H r c : ℝ}
    {F : Test d k} {A : DI.Item} {P : DI.Sample.Path n m} {S : Progressions m}
    {U : Fin I.n → ℕ} {w : Pt n → ℝ}

variable {f l p : ℕ} {L B : ℝ} {S₀ : DK.Frame k}
    {G : Law d k} {W : Law f k}

def rowsMap (S₀ : DK.Frame k) : Vec k →ₗ[ℝ] Vec k where
  toFun z i := rowValue (S₀.M i) z
  map_add' x y := funext fun i => DJ.char_add _ _ _
  map_smul' a x := by
    ext i
    simp only [rowValue,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => by ring

def joint (S₀ : DK.Frame k) (G : Law d k) (W : Law f k)
    (x y : Vec d × Vec f) : Vec k :=
  rowsMap S₀ (G.cross x.1 y.1) + W.cross x.2 y.2

lemma cross_sum (G : Law d k) (x y z : Vec d) :
    G.cross (x+y) z = G.cross x z + G.cross y z := by
  ext i
  simp only [Law.cross,Pi.add_apply,mul_add,add_mul,sum_add_distrib]

lemma cross_sum' (G : Law d k) (x y z : Vec d) :
    G.cross x (y+z) = G.cross x y + G.cross x z := by
  ext i
  simp only [Law.cross,Pi.add_apply,mul_add,sum_add_distrib]

lemma cross_diff (G : Law d k) (x y z : Vec d) :
    G.cross (x-y) z = G.cross x z - G.cross y z := by
  ext i
  simp only [Law.cross,Pi.sub_apply,mul_sub,sub_mul,sum_sub_distrib]

lemma cross_diff' (G : Law d k) (x y z : Vec d) :
    G.cross x (y-z) = G.cross x y - G.cross x z := by
  ext i
  simp only [Law.cross,Pi.sub_apply,mul_sub,sum_sub_distrib]

lemma cross_self (G : Law d k) (x : Vec d) : G.cross x x = 0 :=
  funext (G.alternating x)

lemma correction.change (G : Law d k) (e u r a b : Vec d) :
    correction G (e+a) (u-a-b) (r+b) =
    correction G e u r + G.cross a e + G.cross r b +
      G.cross a u + G.cross u b - G.cross a b := by
  simp only [correction,cross_sum,cross_sum',cross_diff,cross_diff',cross_self]
  rw [Signal.cross_reverse G e a,Signal.cross_reverse G b r]
  abel

end DH
end FourTerm
