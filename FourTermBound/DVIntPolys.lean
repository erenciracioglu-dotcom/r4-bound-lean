module

public import FourTermBound.DVSplitAffine

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


open Grid Smoothing
namespace DQ

structure Line (α : Type) where
  c : ℤ
  l : α → ℤ

structure Quadric (α : Type) where
  base : Line α
  q : α → α → ℤ

variable {α : Type} [Fintype α] {q j n : ℕ}

def Line.eval (L : Line α) (x : α → ℤ) := L.c + ∑ r, L.l r * x r

def Quadric.eval (Q : Quadric α) (x : α → ℤ) :=
  Q.base.eval x + ∑ r, ∑ t, Q.q r t * x r * x t

def Quadric.hessian (Q : Quadric α) (r t : α) := Q.q r t + Q.q t r

lemma mod_add {x x' y y' : ℤ} (h : (q:ℤ) ∣ x-x') (h' : (q:ℤ) ∣ y-y') :
    (q:ℤ) ∣ x+y - (x'+y') := by
  rw [add_sub_add_comm]
  exact dvd_add h h'

lemma mod_mul {x x' y y' : ℤ} (h : (q:ℤ) ∣ x-x') (h' : (q:ℤ) ∣ y-y') :
    (q:ℤ) ∣ x*y - x'*y' := by
  rw [show x*y - x'*y' = (x-x')*y + x'*(y-y') by ring]
  exact dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_right h' _)

lemma mod_sum {f g : α → ℤ} (h : ∀ i, (q:ℤ) ∣ f i-g i) :
    (q:ℤ) ∣ (∑ i, f i) - ∑ i, g i := by
  rw [← sum_sub_distrib]
  exact Finset.dvd_sum fun i _ => h i

variable {x y : α → ℤ} {f : Pt j → Pt n → α → ℤ}

lemma Line.mod_eval (L : Line α) (h : ∀ r, (q:ℤ) ∣ x r - y r) :
    (q:ℤ) ∣ L.eval x - L.eval y :=
  mod_add (by simp) (mod_sum fun r => mod_mul (by simp) (h r))

lemma Quadric.mod_eval (Q : Quadric α) (h : ∀ r, (q:ℤ) ∣ x r - y r) :
    (q:ℤ) ∣ Q.eval x - Q.eval y :=
  mod_add (Q.base.mod_eval h) (mod_sum fun r =>
    mod_sum fun t => mod_mul (mod_mul (by simp) (h r)) (h t))

lemma Line.split (L : Line α) (h : ∀ r, SplitAffine (fun i v => (f i v r:ℝ))) :
    SplitAffine (fun i v => (L.eval (f i v):ℝ)) := by
  simp only [eval,Int.cast_add,Int.cast_sum,Int.cast_mul]
  exact (SplitAffine.const _).add (SplitAffine.sum _ _ fun r => (h r).scale _)

lemma Quadric.mixed (Q : Quadric α) (h : ∀ r, SplitAffine (fun i v => (f i v r:ℝ))) :
    Mixed (fun i v => (Q.eval (f i v):ℝ)) := by
  simp only [eval,Int.cast_add,Int.cast_sum,Int.cast_mul,mul_assoc]
  exact (Q.base.split h).mixed.add
    (Mixed.sum _ _ fun r => Mixed.sum _ _ fun t => ((h r).product (h t)).scale _)

abbrev Args (m s n : ℕ) := Fin m ⊕ Fin s ⊕ Fin n

def args {m s : ℕ} (z : Pt m) (u : Pt s) (v : Pt n) : Args m s n → ℤ :=
  Sum.elim z (Sum.elim u v)

lemma args_mod {m s : ℕ} {z z' : Pt m} {u u' : Pt s} {v v' : Pt n}
    (hz : Matches q z z') (hu : Matches q u u') (hv : Matches q v v') :
    ∀ r, (q:ℤ) ∣ args z u v r - args z' u' v' r := by
  rintro (r|r|r)
  · exact hz r
  · exact hu r
  · exact hv r

lemma args_split {m s : ℕ} {z : Pt j → Pt n → Pt m}
    (h : ∀ r, SplitAffine fun i v => (z i v r:ℝ)) (u : Pt s) :
    ∀ r, SplitAffine fun i v => (args (z i v) u v r:ℝ) := by
  rintro (r|r|r)
  · exact h r
  · exact SplitAffine.const (u r)
  · exact SplitAffine.right (Affine.coord _)

end DQ
end FourTerm
