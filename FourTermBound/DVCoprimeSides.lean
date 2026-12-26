module

public import FourTermBound.DVAffineRoute
public import Mathlib.Data.Nat.Factorial.Basic

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DI.Sample
variable {I J : Box} {n m N : ℕ} {f : Pt I.n → ℝ} {a c b t : ℝ}

variable {i j : Fin 32} {L : ℕ}

def side (L : ℕ) (i : Fin 32) := Nat.factorial 32 * (L + i.val) + 1

def span (L : ℕ) := Nat.factorial 32 * (L + 32) + 1

def parameters (L : ℕ) : Box where
  n := 32
  H := side L
  pos _ := Nat.succ_pos _

lemma factor (L : ℕ) (i : Fin 32) :
    Nat.Coprime (side L i) (Nat.factorial 32) :=
  (Nat.coprime_mul_left_add_left _ _ _).mpr (Nat.coprime_one_left _)

lemma six (L : ℕ) (i : Fin 32) : Nat.Coprime (side L i) 6 :=
  (factor L i).of_dvd_right (Nat.dvd_factorial (by decide) (by decide))

lemma prime_to (L : ℕ) (h : i < j) : Nat.Coprime (side L i) (side L j) := by
  have he : side L j = side L i + Nat.factorial 32 * (j.val-i.val) := by
    rw [side,side,add_right_comm,← mul_add]
    congr 2
    omega
  rw [he,Nat.coprime_self_add_right]
  exact (factor L i).mul_right ((factor L i).of_dvd_right
    (Nat.dvd_factorial (by omega) (by omega)))

theorem pairwise (L : ℕ) : Pairwise (fun i j => Nat.Coprime (side L i) (side L j)) := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with h|h
  · exact prime_to L h
  exact (prime_to L h).symm

lemma below (L : ℕ) (i : Fin 32) : side L i ≤ span L :=
  Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_left i.isLt.le _)) _

lemma scale (L : ℕ) (i : Fin 32) : Nat.factorial 32 * L ≤ side L i :=
  (Nat.mul_le_mul_left _ (Nat.le_add_right L i.val)).trans (Nat.le_succ _)

lemma wide (L : ℕ) (i : Fin 32) : L ≤ side L i :=
  (Nat.le_mul_of_pos_left L (Nat.factorial_pos _)).trans (scale L i)

lemma twice (hL : 33 ≤ L) (i : Fin 32) : span L ≤ 2 * side L i := by
  have hh := Nat.mul_le_mul_left (Nat.factorial 32) hL
  have hp := Nat.factorial_pos 32
  have hl := scale L i
  unfold span
  rw [Nat.mul_add]
  omega

end DI.Sample
end FourTerm
