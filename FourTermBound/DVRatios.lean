module

public import FourTermBound.DVSupport

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing
namespace CY
open DQ
variable {j s n a d k m p e q : ℕ} {D : System j s n a d k} {W : Inverse D}

variable {l r b : ℕ}

def Possible (p e b : ℕ) (A B : Fin l → Pt n) (u : Pt l) :=
  ∃ (z : Pt n) (x : Pt l), Matches (p^(b+1)) u x ∧ ∀ i,
    (p^e:ℤ) ∣ pairing (A i) z + x i * pairing (B i) z ∧
    ¬ (p^e:ℤ) ∣ p^b * pairing (B i) z

def values (p e b : ℕ) (A B : Fin l → Pt n) :=
  (cube l (p^(b+1))).filter (Possible p e b A B)

def Ratios : Prop :=
  ∀ (p e b n r : ℕ) (A B : Fin (Dprime r) → Pt n),
    p.Prime → n ≤ r → (values p e b A B).card ≤ (p^(b+1))^(2*quarter r)

lemma possible_bound (hp : p.Prime) (hr : n ≤ r) (hrat : Ratios)
    (e b : ℕ) (A B : Fin (Dprime r) → Pt n) :
    ((p:ℝ)^(b+1))^(2*quarter r) *
      avg (cube (Dprime r) (p^(b+1))) (fun x => if Possible p e b A B x then 1 else 0) ≤ 1 := by
  rw [avg,← sum_filter,sum_const,nsmul_eq_mul,mul_one,cube_card,← mul_div_assoc]
  have ht : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  rw [Nat.cast_pow,Nat.cast_pow,div_le_iff₀ (by positivity),one_mul]
  have hh : ((values p e b A B).card:ℝ) ≤ ((p:ℝ)^(b+1))^(2*quarter r) := by
    exact_mod_cast hrat p e b n r A B hp hr
  apply (mul_le_mul_of_nonneg_left hh (by positivity :
    0 ≤ ((p:ℝ)^(b+1))^(2*quarter r))).trans
  rw [← pow_add]
  exact le_of_eq (congrArg (((p:ℝ)^(b+1)) ^ ·) (by unfold Dprime quarter; ring))

lemma pairing_smul (u : ℤ) (x y : Pt n) : pairing (u • x) y = u * pairing x y := by
  simp only [pairing,Pi.smul_apply,smul_eq_mul,mul_assoc,mul_sum]

structure Diagonal (R : Directions W (p^e) m) (U : Fin m → Pt (a+k)) (l : ℕ) where
  move : (Fin l ↪ Fin m) → Pt l → Pt D.m
  change : ∀ I x t i, Matches (p^e) (column (R.J (t + move I x)) (I i))
    (column (R.J t) (I i) + x i • times (D.h^2) (U (I i)))

end CY
end FourTerm
