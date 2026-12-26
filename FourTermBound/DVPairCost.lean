module

public import FourTermBound.DVPairFiber

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DI.Sample
namespace DG
variable {n m p d N D k u l : ℕ} {I J : Box} {b R : ℝ}


variable {z w y : Pair} {s : Finset Pair}

lemma primitive.cost (hz : primitive N k z) (hn : 0 < N) (hu : N ≤ u) (hk : 0 < k)
    (hs : s ⊆ square u) (he : ∀ w ∈ s, ∀ y ∈ s, value z w = value z y) :
    s.card * N ≤ 5 * k^2 * u := by
  let q := z.1.gcd z.2 * (2*u) / z.1.natAbs
  have hq : q * N ≤ k^2 * (2*u) :=
    calc
      _ ≤ q * (z.1.natAbs * k) := Nat.mul_le_mul_left _ hz.1
      _ = q * z.1.natAbs * k := (Nat.mul_assoc _ _ _).symm
      _ ≤ z.1.gcd z.2 * (2*u) * k := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
      _ ≤ k * (2*u) * k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hz.2)
      _ = _ := by ring
  have hN : N ≤ k^2*u := hu.trans (Nat.le_mul_of_pos_left _ (pow_pos hk _))
  apply (Nat.mul_le_mul_right N (fiber_size (hz.ne hn) hs he)).trans
  change (2*q+1)*N ≤ _
  rw [add_mul,one_mul,mul_assoc]
  nlinarith only [hq,hN]

lemma square_price (hk : (k:ℝ) ≤ exp (2*R)) (hb : 100 ≤ b) (hr : b ≤ R) :
    20 * exp b * (k:ℝ)^2 ≤ exp (10*R) := by
  have ht : 20 ≤ exp R := by linarith only [hb,hr,add_one_le_exp R]
  apply (mul_le_mul (mul_le_mul ht (exp_monotone hr) (exp_pos _).le (exp_pos _).le)
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hk _) (sq_nonneg _) (by positivity)).trans
  rw [sq,← exp_add,← exp_add,← exp_add,exp_le_exp]
  linarith only [hb,hr]

lemma primitive.cap (hz : primitive N k z) (hn : 0 < N) (hu : N ≤ u) (hk : 0 < k)
    (hs : s ⊆ square u) (he : ∀ w ∈ s, ∀ y ∈ s, value z w = value z y)
    (hc : (k:ℝ) ≤ exp (2*R)) (hb : 100 ≤ b) (hr : b ≤ R)
    {H : ℕ} (hH : (H:ℝ) ≤ exp b*u*N) :
    (↑(4*H:ℕ):ℝ)*s.card ≤ exp (10*R)*((square u).card:ℝ) := by
  have ht : (s.card:ℝ)*N ≤ 5*(k:ℝ)^2*u := by exact_mod_cast hz.cost hn hu hk hs he
  have hp : (u:ℝ)^2 ≤ ((square u).card:ℝ) := by
    rw [square,card_product,band_size,Nat.cast_mul,sq]
    exact mul_self_le_mul_self (Nat.cast_nonneg _) (by exact_mod_cast (show u ≤ 2*u+1 by omega))
  rw [Nat.cast_mul,Nat.cast_ofNat]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH
    (by norm_num : (0:ℝ) ≤ 4)) (Nat.cast_nonneg _)).trans
  apply le_trans _ (mul_le_mul (square_price hc hb hr) hp (sq_nonneg _) (exp_pos _).le)
  linarith only [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 4*exp b*u)]

end DG
end FourTerm
