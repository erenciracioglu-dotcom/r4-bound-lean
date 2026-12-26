module

public import FourTermBound.DVCXProduct
public import FourTermBound.DVFactors

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace CX
open scoped Pointwise
variable {m a b k : ℕ} {r C : ℝ} {H : Pencil a b m} {A : Hess m}

variable {P : Fin a → Form m} {Q : Fin b → Form m} {D : Fin b → Vec a}


def correct (P : Fin a → Form m) (Q : Fin b → Form m) (D : Fin b → Vec a)
    (v : Fin b) : Form m where
  c := (Q v).c - ∑ i, D v i * (P i).c
  l j := (Q v).l j - ∑ i, D v i * (P i).l j
  H j k := (Q v).H j k - ∑ i, D v i * (P i).H j k
  symm j k := by
    rw [(Q v).symm j k]
    exact congrArg _ (sum_congr rfl fun i _ => congrArg _ ((P i).symm j k))

lemma correct_eval (P : Fin a → Form m) (Q : Fin b → Form m) (D : Fin b → Vec a)
    (z : Vec m) (v : Fin b) :
    (correct P Q D v).eval z = (Q v).eval z - ∑ i, D v i * (P i).eval z := by
  simp only [Form.eval,correct,mul_add,mul_sum,sum_add_distrib,sub_mul,sum_sub_distrib,
    sum_mul,div_eq_mul_inv,mul_assoc]
  rw [sum_comm (s:=univ (α:=Fin a)) (t:=univ (α:=Fin m))
    (f:=fun i j => D v i * ((P i).l j * z j))]
  have hh (j : Fin m) :
      (∑ k, ∑ i, D v i * ((P i).H j k * (z k * (z j * (2:ℝ)⁻¹)))) =
      ∑ i, ∑ k, D v i * ((P i).H j k * (z k * (z j * (2:ℝ)⁻¹))) := sum_comm
  simp_rw [hh]
  rw [sum_comm (s:=univ (α:=Fin a)) (t:=univ (α:=Fin m))
    (f:=fun i j => ∑ k, D v i * ((P i).H j k * (z k * (z j * (2:ℝ)⁻¹))))]
  ring

lemma values_correct (P : Fin a → Form m) (Q : Fin b → Form m) (D : Fin b → Vec a)
    (z : Vec m) :
    values (correct P Q D) z = values Q z - DT.mat D (values P z) := by
  funext v
  exact correct_eval P Q D z v

lemma pencil_correct (P : Fin a → Form m) (Q : Fin b → Form m) (D : Fin b → Vec a)
    (x : Vec a) (y : Vec b) :
    pencil P (correct P Q D) (x,y) = pencil P Q (x-adjoint D y,y) := by
  funext j l
  simp only [pencil,correct,LinearMap.coe_mk,AddHom.coe_mk,adjoint,Pi.sub_apply,
    mul_sub,sub_mul,mul_sum,sum_mul,sum_sub_distrib,mul_assoc]
  rw [sum_comm (s:=univ (α:=Fin b)) (t:=univ (α:=Fin a))
    (f:=fun i v => y i * (D i v * (P v).H j l))]
  ring

def Strong (P : Fin a → Form m) (Q : Fin b → Form m) (C : ℝ) :=
  ∀ (x : Vec a) (y : Vec b) (r : ℝ), 0 ≤ r →
    Low (pencil P Q (x,y)) (a+b-1) r → ∀ j, |x j| ≤ C*r

lemma Adjusts.strong (h : Adjusts (pencil P Q) D (a+b-1) C) :
    Strong P (correct P Q D) C := by
  intro x y r hr hL
  rw [pencil_correct] at hL
  exact h.lower _ _ r hr hL

end CX
end FourTerm
