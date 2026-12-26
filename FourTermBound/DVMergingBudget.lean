module

public import FourTermBound.DVPairGeometry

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

variable {f l p : ℕ} {L B : ℝ} {S₀ : DK.Frame k}
    {G : Law d k} {W : Law f k}



open Signal.Selection
variable {K₀ : Vec d →ₗ[ℝ] Vec d} {T : Vec f →ₗ[ℝ] Vec d} {M₀ : DK.Frame f}
  {P : DI.Sample.Path n J.n} {g₀ : Orbit J.n d k} {H₀ : AddSubgroup (Vec k)}


open DK
variable {R : System d f}

namespace Pairs
variable {Q : Pairs n d k f}

open Cluster

structure Room (J : Box) (d k f : ℕ) (L B C : ℝ) : Prop where
  one : 1 ≤ L
  small : L ≤ B
  target : (d:ℝ) ≤ L
  count : (k:ℝ) ≤ L
  partner : (f:ℝ) ≤ L
  size : ((d+f:ℕ):ℝ) ≤ B
  stacked : Stacked.cost (d+f) (L+L) ≤ B
  sectionCost : Resolution.cost d L ≤ B
  edges : ∀ i, exp (8*B) < edge J i
  slow : 9*B ≤ C
  rat : (k:ℝ)*(9*B) ≤ C

variable {C : ℝ}

lemma Room.double (h : Room J d k f L B C) : ((d+f:ℕ):ℝ) ≤ L+L := by
  rw [Nat.cast_add]
  exact add_le_add h.target h.partner

lemma Room.final (h : Room J d k f L B C) : B ≤ C := by
  linarith only [h.one,h.small,h.slow]

def pairCost (b : ℝ) := b^2200
def combinedCost (b : ℝ) := b^3000

lemma staging (hb : 100 ≤ b) : 10000*(b^400*pairCost b) ≤ combinedCost b := by
  have hh : 1 ≤ b := by linarith only [hb]
  unfold pairCost combinedCost
  rw [← pow_add]
  have he : 10000 ≤ b^2 := by nlinarith only [hb]
  apply (mul_le_mul_of_nonneg_right he (by positivity)).trans
  rw [← pow_add]
  exact pow_le_pow_right₀ hh (by decide)

lemma room (hr : Ranges I J N U b) (hf : Data F b) (ha : (f:ℝ) ≤ b^400) :
    Room J d k f (pairCost b) (combinedCost b) (commonCost b) := by
  have hb := hr.large
  have hp : 1 ≤ b := by linarith only [hb]
  have hv : b ≤ b^400 := le_self_pow₀ hp (by decide)
  have hw : b^400 ≤ pairCost b := pow_le_pow_right₀ hp (by decide)
  have hh : pairCost b ≤ combinedCost b := pow_le_pow_right₀ hp (by decide)
  have hl := hp.trans (hv.trans hw)
  have hm := hl.trans hh
  have he := staging hb
  have ht : 10000*(b*combinedCost b) ≤ commonCost b :=
    factor_cost (i:=3000) (j:=3600) hb (by decide)
  have hu : 10000*(b*combinedCost b) ≤ log N :=
    (factor_cost (i:=3000) (j:=200000) hb (by decide)).trans hr.length
  have hd := hf.horiz.trans hv
  have hs : combinedCost b ≤ b*combinedCost b := le_mul_of_one_le_left
    (by linarith only [hm]) hp
  have h₁ := le_mul_of_one_le_right (show (0:ℝ) ≤ b^400 by linarith only [hp,hv]) hl
  refine ⟨hl,hh,hd.trans hw,hf.central.trans (hv.trans hw),ha.trans hw,?_,?_,?_,?_,?_,?_⟩
  · rw [Nat.cast_add]
    linarith only [hd,ha,h₁,he,hv,hp]
  · unfold Stacked.cost
    rw [Nat.cast_add]
    apply le_trans _ he
    rw [← mul_assoc,show pairCost b+pairCost b = 2*pairCost b by ring,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [hd,ha,hv,hp]) (by linarith only [hl])
  · unfold Resolution.cost
    apply le_trans _ he
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [hd,hv,hp]) (by linarith only [hl])
  · intro i
    apply lt_of_le_of_lt _ (Common.long_edge (B:=2*combinedCost b) hr.toSides
      (by linarith only [hm]) (by linarith only [hu,hm,hs]) i)
    exact exp_monotone (by linarith only [hm])
  · linarith only [ht,hs,hm]
  have hk := mul_le_mul_of_nonneg_right hf.central (show 0 ≤ combinedCost b by linarith only [hm])
  linarith only [ht,hk,hs,hm]

end Pairs

end DH
end FourTerm
