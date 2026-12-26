module

public import FourTermBound.DVCZSift
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace CZ
open ShiftRoth ShiftRoth.Pair ShiftRoth.Pair.Optimize ShiftRoth.Pair.Optimize.Levels
set_option exponentiation.threshold 4096
variable {G : Type} [Fintype G] [AddCommGroup G]
variable {Γ Λ : Finset (CharG G)} {a L b r u : ℝ}
variable {A C U P : Finset G}

variable {n m : ℕ} {δ : ℝ}

variable {x y : Fin m → G}

def copies (A : Finset G) (m : ℕ) : Finset (Fin m → G) :=
  Fintype.piFinset fun _ => A

omit [AddCommGroup G] [Fintype G] in
lemma copies_mem : x ∈ copies A m ↔ ∀ i, x i ∈ A := Fintype.mem_piFinset

omit [AddCommGroup G] [Fintype G] in
lemma copies_ne (ha : A.Nonempty) (m : ℕ) : (copies A m).Nonempty := by
  obtain ⟨x,hx⟩ := ha
  exact ⟨fun _ => x,copies_mem.mpr fun _ => hx⟩

omit [AddCommGroup G] [Fintype G] in
lemma copies_size (A : Finset G) (m : ℕ) : size (copies A m) = size A^m := by
  simp [copies,Fintype.card_piFinset,size]

omit [AddCommGroup G] [Fintype G] in
lemma copies_avg (A : Finset G) (f : Fin m → G → ℝ) :
    ShiftRoth.avg (copies A m) (fun x => ∏ i, f i (x i)) =
    ∏ i, ShiftRoth.avg A (f i) := by
  simp only [ShiftRoth.avg,copies,size,Fintype.card_piFinset,Nat.cast_prod,prod_div_distrib,
    prod_univ_sum]

omit [AddCommGroup G] [Fintype G] in
lemma copies_flag (A : Finset G) (x : Fin m → G) :
    flag (x ∈ copies A m) = ∏ i, flag (x i ∈ A) := by
  by_cases h : x ∈ copies A m
  · simp [flag_one h,flag_one (copies_mem.mp h _)]
  rw [flag_zero h]
  obtain ⟨i,hi⟩ := not_forall.mp (mt copies_mem.mpr h)
  exact (prod_eq_zero (mem_univ i) (flag_zero hi)).symm

omit [AddCommGroup G] [Fintype G] in
lemma copies_mass (A : Finset G) (x : Fin m → G) :
    mass (copies A m) x = ∏ i, mass A (x i) := by
  simp only [mass,copies_flag,copies_size,prod_div_distrib,prod_const,card_univ,Fintype.card_fin]

lemma copies_corr (A : Finset G) (b : ℝ) (x : Fin m → G) :
    corr (copies A m) (b^m) x = ∏ i, corr A b (x i) := by
  simp only [corr,copies_mass,Pi.add_apply,← prod_mul_distrib]
  have he := Fintype.prod_sum (κ:=fun _ : Fin m => G)
    (fun i y => mass A (x i+y)*mass A y)
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,he]

lemma copies_moment (A U : Finset G) (m n : ℕ) (b : ℝ) :
    moment (copies A m) (copies U m) (b^m) n = (moment A U b n)^m := by
  simp only [moment,copies_corr,Pi.sub_apply,← prod_pow]
  have hu (x : Fin m → G) := copies_avg U (fun i y => corr A b (x i-y)^n)
  simp only [hu]
  rw [copies_avg U (fun _ : Fin m => fun x => ShiftRoth.avg U (fun y => corr A b (x-y)^n)),
    prod_const,card_univ,Fintype.card_fin]

end CZ
end FourTerm
