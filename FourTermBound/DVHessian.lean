module

public import FourTermBound.DVOrdinary

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DK
open scoped ComplexConjugate

variable {n : ℕ} {I : Box}

def bilinear (Q : Quad n) (u v : Pt n) : ℝ :=
  ∑ i, ∑ j, Q.q i j * u i * v j

def hessian (Q : Quad n) (i j : Fin n) := Q.q i j + Q.q j i

lemma delta (Q : Quad n) (x u v : Pt n) :
    Q.eval (x+u+v) - Q.eval (x+u) - (Q.eval (x+v) - Q.eval x) =
      bilinear Q u v + bilinear Q v u := by
  let l (x : Pt n) := ∑ i, Q.l i*x i
  have hl (x y : Pt n) : l (x+y) = l x + l y := by
    simp only [l,Pi.add_apply,Int.cast_add,mul_add,sum_add_distrib]
  have h (x : Pt n) : Q.eval x = Q.c + l x + bilinear Q x x := rfl
  have h₁ (x y z : Pt n) : bilinear Q (x+y) z = bilinear Q x z + bilinear Q y z := by
    simp only [bilinear,Pi.add_apply,Int.cast_add,mul_add,add_mul,sum_add_distrib]
  have h₂ (x y z : Pt n) : bilinear Q x (y+z) = bilinear Q x y + bilinear Q x z := by
    simp only [bilinear,Pi.add_apply,Int.cast_add,mul_add,sum_add_distrib]
  simp only [h,hl,h₁,h₂]
  ring

lemma difference (Q : Quad n) (x : Pt n) (i j : Fin n) (a b : ℕ) :
    Q.eval (x+axis j+a • axis i) - Q.eval (x+axis j+b • axis i) =
      ((a:ℝ)-b)*hessian Q i j + (Q.eval (x+a • axis i)-Q.eval (x+b • axis i)) := by
  have he (m : ℕ) : Q.eval (x+axis j+m • axis i) - Q.eval (x+axis j) -
      (Q.eval (x+m • axis i) - Q.eval x) = m*hessian Q i j := by
    rw [delta]
    simp [bilinear,axis,Pi.single_apply,ite_mul,mul_ite,hessian]
    ring
  linarith only [he a,he b]

def fshift (Q : Quad n) (i : Fin n) (x : Pt n) (a : ℕ) := wave (Q.eval (x+a • axis i))

def correlation (I : Box) (Q : Quad I.n) (i : Fin I.n) (a b : ℕ) :=
  ‖cavg I.sites (fun x => fshift Q i x a * conj (fshift Q i x b))‖

lemma corr_small (I : Box) (Q : Quad I.n) (i : Fin I.n) (a b : ℕ) :
    correlation I Q i a b ≤ 1 := by
  apply cavg.norm_le I.present
  intro x _
  simp [fshift]

lemma corr_geo (I : Box) (Q : Quad I.n) (i j : Fin I.n) (a b : ℕ) :
    correlation I Q i a b * |residual (((a:ℝ)-b)*hessian Q i j)| ≤ 1/(I.H j:ℝ) := by
  apply geometric
  · intro x
    simp [fshift]
  · intro x
    simp only [fshift,← wave.sub]
    rw [difference,wave.add]

end DK
end FourTerm
