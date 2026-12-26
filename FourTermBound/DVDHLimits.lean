module

public import FourTermBound.DVDHOuterPair
public import FourTermBound.DVDHCount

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

open CX
variable {t : ℕ} {L B : ℝ} {H₀ : AddSubgroup (Vec k)}

structure Limits (b B L H r : ℝ) (t n : ℕ) : Prop where
  high : 100 ≤ B
  large : 100 ≤ L
  axes : (n:ℝ) ≤ L
  count : (t:ℝ) ≤ L
  rows : 11*(12*B) ≤ L
  modes : 22*(12*B)*t ≤ L
  room : 8*(B+Phase.overhead t L) ≤ H
  charge : t*(3*L)+L < r

def firstCost (b : ℝ) := b^7500
def rowCost (b : ℝ) := b^181000

lemma check_limits (hb : 100 ≤ b) (hB : 100 ≤ B) (hL : B ≤ L)
    (h₁ : 10000*(b*B) ≤ L) (h₂ : 10000*(b*L) ≤ H) (h₃ : H ≤ r)
    (ht : (t:ℝ) ≤ 2*b) (hn : n = 32) : Limits b B L H r t n := by
  have ha := mul_le_mul_of_nonneg_right ht (show 0 ≤ B by linarith only [hB])
  have hc := mul_le_mul_of_nonneg_right ht (show 0 ≤ L by linarith only [hB,hL])
  have he : b ≤ b*B := le_mul_of_one_le_right (by linarith only [hb]) (by linarith only [hB])
  have hu : B ≤ b*B := le_mul_of_one_le_left (by linarith only [hB]) (by linarith only [hb])
  have hv : L ≤ b*L := le_mul_of_one_le_left (by linarith only [hB,hL]) (by linarith only [hb])
  refine ⟨hB,hB.trans hL,?_,?_,?_,?_,?_,?_⟩
  · rw [hn,Nat.cast_ofNat]; linarith only [hB,hL]
  · linarith only [h₁,he,ht,hb]
  · linarith only [hu,h₁,hB]
  · linarith only [ha,h₁,hu,hB]
  · unfold Phase.overhead
    linarith only [hc,h₂,hv,hL,hB]
  linarith only [h₃,h₂,hc,hv,hL,hB]

lemma factor_cost (hb : 100 ≤ b) {i j : ℕ} (h : i+3 ≤ j) :
    10000*(b*b^i) ≤ b^j := by
  have hp : 1 ≤ b := by linarith only [hb]
  have he : 10000 ≤ b^2 := by nlinarith only [hb]
  calc
    _ ≤ b^2*(b*b^i) := mul_le_mul_of_nonneg_right he (by positivity)
    _ = b^(i+3) := by rw [pow_add]; ring
    _ ≤ _ := pow_le_pow_right₀ hp h

lemma enough (hb : 100 ≤ b) (ht : (t:ℝ) ≤ 2*b) (hn : n = 32) :
    Limits b (firstCost b) (rowCost b) (logBound b) (b^190000) t n := by
  have hp : 1 ≤ b := by linarith only [hb]
  unfold firstCost rowCost logBound
  exact check_limits hb (hb.trans (le_self_pow₀ hp (by decide)))
    (pow_le_pow_right₀ hp (by decide)) (factor_cost hb (by decide))
    (factor_cost hb (by decide)) (pow_le_pow_right₀ hp (by decide)) ht hn

end DH
end FourTerm
