module

public import FourTermBound.DVOnePair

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

variable {r : ℕ}

lemma space_left
    (hr : Nstar a (a+(d+k)) + 2*j + 2*(a+(d+k))*(j+(n+s)) + 2 ≤ r)
    (hm : m < Sstar a (a+(d+k))) :
    8*(a+k)^2 + 9 + Fintype.card (Tests j s n a d k ⊕
      Family.Earlier a k m ⊕ Family.Earlier a k m) + Fintype.card (Family.Earlier a k m) ≤ r := by
  simp only [Tests,Family.Earlier,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  let t := a+(d+k)
  let S := Sstar a t
  have ht : a+k ≤ t := by unfold t; omega
  have h₁ := Nat.pow_le_pow_left ht 2
  have h₂ : (a+k)*m ≤ t*S := Nat.mul_le_mul ht hm.le
  have h₃ : t ≤ t*S := Nat.le_mul_of_pos_right _ ((Nat.zero_le m).trans_lt hm)
  have h₄ : (a+k)*(s+n+j) ≤ t*(j+(n+s)) :=
    Nat.mul_le_mul ht (by omega)
  change 8*t^2 + 4*t*S + 10 + 2*j + 2*t*(j+(n+s)) + 2 ≤ r at hr
  have hd : d ≤ t := by unfold t; omega
  rw [mul_assoc 4,mul_assoc 2 t] at hr
  omega

theorem PairChoice.linearizations (h : PairChoice) : Linearizations := by
  intro j s n a d k r D W p e _ hp he hd hr hg
  apply Extend.linearize hp
  intro m hm F b hb
  obtain ⟨x,y,hx,hy,hz,hn⟩ := h j s n a d k r p e D _ _ F.onV F.onY b
    hp ((dvd_pow_self p he.ne').trans hd) hg hb (space_left hr hm)
  exact ⟨F.extend x y hx hy hz,_,F.rows_extend _ _ _ _ _,hn⟩

end CY

theorem pair_conditional {C : ℕ} {c δ : ℝ}
    (hC : 100000 ≤ C) (hc : 0 < c) (hc' : c ≤ 1/4)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (pairs : CY.PairChoice)
    (forward : ToMod C c δ) : Claim :=
  directions_conditional hC hc hc' hδ hδ' pairs.linearizations forward

end FourTerm
