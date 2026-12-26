module

public import FourTermBound.DVManyRows
public import FourTermBound.DVPairInverse

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DJ
open Grid Smoothing
variable {n a l d k C : ℕ} {b : ℝ} {R : Blocks n a l} {U : Progressions n}
  {F : Test d k} {g : Orbit n d k} {N : Vec a} {M : Fin a → ℕ}

open Pack
variable {P : Pivots a k} {u : Pt k} {ν : Vec a} {r w θ τ A L : ℝ}

lemma hits_average {X Y : ℕ} {S : Finset ℕ} (hx : 0 < X) (hs : S ⊆ range X)
    (hsize : (X:ℝ) ≤ exp A*S.card) (hL : 0 ≤ L) (hw : A+L ≤ w)
    (h : ∀ t ∈ S, Y * |residual (t*θ+τ)| ≤ exp L) :
    exp (-w) ≤ avg (range X) (fun i => invAmp Y θ τ i) := by
  have h₁ (t : ℕ) (ht : t ∈ S) : exp (-L) ≤ invAmp Y θ τ t := by
    rw [invAmp,Int.cast_natCast,exp_neg]
    exact inv_anti₀ (Pack.pos _ _) (max_le (one_le_exp hL) (h t ht))
  have he := (sum_le_sum h₁).trans (sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => (positive _ _ _ _).le))
  rw [sum_const,nsmul_eq_mul] at he
  rw [avg,card_range,le_div_iff₀ (by exact_mod_cast hx)]
  apply le_trans _ he
  apply le_trans (mul_le_mul_of_nonneg_left hsize (exp_pos _).le)
  rw [← mul_assoc,← exp_add,mul_comm (S.card:ℝ)]
  exact mul_le_mul_of_nonneg_right (exp_monotone (by linarith only [hw])) (Nat.cast_nonneg _)

lemma rough_loss (h : Input C b R U F N) (hb : 100 ≤ b) :
    packLoss d k (b^12) (b^12) + 10*b^12 + 12*b^12 ≤ b^16 := by
  have h₁ := mul_le_mul_of_nonneg_right h.data.horiz (show 0 ≤ b^12 by positivity)
  have h₂ := mul_le_mul_of_nonneg_right h.data.central (show 0 ≤ b^12 by positivity)
  unfold packLoss
  linarith only [h₁,h₂,power_step hb (by decide : 13 < 16),
    power_step hb (by decide : 12 < 13),show 0 ≤ b^12 by positivity]

theorem Spans.rough (hp : Spans R U F g b (b^12) P) (h : Input C b R U F N) (hb : 100 ≤ b)
    (hl : 0 < l) (ho : Observed R U F g b (b^12) u ν) (i : Fin a) :
    RationalClose (mixedFreq P U u ν i) (N i) (b^16) := by
  let j : Fin l := ⟨0,hl⟩
  obtain ⟨W,hW,hs,τ,ht⟩ := hp.hits h (size12 hb) ho i j
  have ha := hits_average (U.nonempty _) hW hs (by positivity : 0 ≤ 12*b^12)
    (rough_loss h hb) ht
  have hw := le_self_pow₀ (show 1 ≤ b by linarith only [hb]) (by decide : (16:ℕ) ≠ 0)
  apply inverse_side (h.paired i j).1 (h.paired i j).2 (hb.trans hw) hw _ ha
  apply le_trans _ (h.scales i)
  exact exp_monotone (by linarith only [power_step hb (by decide : 16 < 200),hw,hb])

def Approximate (x H B : ℝ) :=
  ∃ q z : ℤ, q ≠ 0 ∧ |(q:ℝ)| ≤ exp B ∧ H^2*|q*x-z| ≤ exp B

theorem Spans.approx (hp : Spans R U F g b (b^12) P) (h : Input C b R U F N) (hb : 100 ≤ b)
    (hl : 0 < l) (ho : Observed R U F g b (b^12) u ν) (i : Fin a) :
    Approximate (delta P u ν i) (N i) (b^18) := by
  obtain ⟨q,z,hq,hq',hz⟩ := hp.rough h hb hl ho i
  have hn : (U.step:ℤ) ≠ 0 := by exact_mod_cast U.positive.ne'
  have hq₀ : (q:ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  have hr := le_self_pow₀ (by linarith only [hb] : 1 ≤ b) (by decide : (16:ℕ) ≠ 0)
  have he := power_step hb (by decide : 16 < 18)
  refine ⟨q*P.D*U.step^2,z,mul_ne_zero (mul_ne_zero hq₀ hp.ne) (pow_ne_zero _ hn),?_,?_⟩
  · rw [Int.cast_mul,Int.cast_mul,Int.cast_pow,Int.cast_natCast,Int.cast_natCast,
      abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q),abs_of_nonneg (sq_nonneg (U.step:ℝ))]
    apply le_trans (mul_le_mul (mul_le_mul hq' hp.size (abs_nonneg _) (exp_pos _).le)
      (pow_le_pow_left₀ (Nat.cast_nonneg _) h.step 2) (sq_nonneg _) (by positivity))
    rw [sq (exp b),← exp_add,← exp_add,← exp_add,exp_le_exp]
    linarith only [hr,he,hb,pow_le_pow_right₀ (show 1 ≤ b by linarith) (by decide : 12 ≤ 16)]
  · push_cast
    apply le_trans _ (hz.trans (exp_monotone (show 8*b^16 ≤ b^18 by linarith only [hr,he,hb])))
    unfold mixedFreq
    exact le_of_eq (by ring_nf)

end DJ
end FourTerm
