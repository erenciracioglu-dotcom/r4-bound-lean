module

public import FourTermBound.DVDDCutoff
public import FourTermBound.DVDDReduction

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing
namespace DD
variable {d k m n f q D N : ℕ} {b r L B : ℝ} {I J : Box} {u : Pt k}
  {x y : Vec d} {G : Law d 1} {T : Vec d → ℂ}

open DH DI.Sample
variable {X : Line J.n d} {Z : Pt J.n → ℝ} {φ : Vec d → ℂ}

open Matrix
namespace Volume
variable {W : Fin (J.n+d) → Twin J.n d} {v : Twin J.n d} {i j : Fin (J.n+d)}
  {ω : Vec (J.n+d)} {s : ℝ}

variable {S : Finset (Fin (J.n+d))} {K : ℝ}

attribute [local irreducible] npowRec

lemma dimension (hb : 100 ≤ b) (hs : Sides J N) (hd : (d:ℝ) ≤ b^290) :
    ((J.n+d:ℕ):ℝ) ≤ b^291 := by
  rw [Nat.cast_add,hs.dim,Nat.cast_ofNat]
  have h₀ : 1 ≤ b^290 := one_le_pow₀ (by linarith only [hb])
  linarith only [h₀,hd,DG.power_room hb (by decide : 290 < 291)]

lemma initial (hb : 100 ≤ b) (hn : ((J.n+d:ℕ):ℝ) ≤ b^291)
    (h : (∏ i, ω i)*(J.sites.card:ℝ) ≤ 4^(J.n+d)) :
    charge J d ω ≤ exp (b^595) := by
  let n := J.n+d
  have hp : 1 ≤ b := by linarith only [hb]
  have ha : (n.factorial:ℝ) ≤ exp ((n:ℝ)*n) := by
    rw [exp_nat_mul]
    apply le_trans (by exact_mod_cast Nat.factorial_le_pow n : (n.factorial:ℝ) ≤ (n:ℝ)^n)
    exact pow_le_pow_left₀ (by positivity) (by linarith only [add_one_le_exp (n:ℝ)]) _
  have hc : (4:ℝ)^n ≤ exp ((n:ℝ)*4) := by
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith only [add_one_le_exp 4]) _
  apply (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans
  apply (mul_le_mul ha hc (by positivity) (by positivity)).trans
  rw [← exp_add,exp_le_exp]
  change (n:ℝ) ≤ _ at hn
  have he : (n:ℝ)*n ≤ b^582 := by
    apply (mul_le_mul hn hn (by positivity) (by positivity)).trans
    rw [← pow_add]
  have hf : (n:ℝ) ≤ b^582 := hn.trans (pow_le_pow_right₀ hp (by decide))
  linarith only [he,hf,DG.power_room hb (by decide : 582 < 595),Nat.cast_nonneg (α:=ℝ) n]

lemma long_edge (hb : 100 ≤ b) (hs : Sides J N) (hN : b^200000 ≤ log N)
    (hk : K ≤ b^1220) (hl : L ≤ b^1220) (j : Fin J.n) :
    exp (L+K) < J.H j := by
  have ha : 1 ≤ b^1220 := one_le_pow₀ (by linarith only [hb])
  have he : L+K+1 < log N := by
    linarith only [ha,hk,hl,hN,DG.power_room hb (by decide : 1220 < 200000)]
  have hu := exp_lt_exp.mpr he
  rw [exp_log (by exact_mod_cast hs.nonzero),exp_add (L+K)] at hu
  have hh : (N:ℝ) ≤ 2*J.H j := by exact_mod_cast hs.half j
  linarith only [hu,hh,mul_le_mul_of_nonneg_left (add_one_le_exp 1) (exp_pos (L+K)).le]

lemma price (hb : 100 ≤ b) (hn : ((J.n+d:ℕ):ℝ) ≤ b^291)
    (hc : charge J d ω ≤ exp (b^595)) {a e : ℕ} (hi : 291+a < e) (hl : 595 < e) :
    exp (((J.n+d:ℕ):ℝ)*b^a)*charge J d ω ≤ exp (b^e) := by
  have hp : 1 ≤ b := by linarith only [hb]
  apply (mul_le_mul_of_nonneg_left hc (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  have h₁ := mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ b^a)
  rw [← pow_add] at h₁
  linarith only [h₁,DG.power_room hb hi,DG.power_room hb hl,
    (show 0 ≤ b^e by positivity)]

end Volume

end DD
end FourTerm
