module

public import FourTermBound.DVRationalAt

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


open Smoothing
variable {u v : Pt n → Vec d} {C : ℝ}


variable {T : Vec d →ₗ[ℝ] Vec f}

lemma LowMap.action (h : LowMap L T) :
    ∃ (p : ℕ) (U : Pt d →+ Pt f), 0 < p ∧ (p:ℝ) ≤ exp L ∧
      ∀ q : ℕ, ∀ y, T (DQ.frac q y) = DQ.frac (p*q) (U y) := by
  obtain ⟨p,hp,he,hu⟩ := h.multiples
  let R : Vec d →ₗ[ℝ] Vec f := (p:ℝ) • T
  obtain ⟨U,hU⟩ := Phase.additive_lift R hu
  refine ⟨p,U,hp,he,fun q y => ?_⟩
  have hq := Phase.lift_fraction R U hU q y
  have hn : (p:ℝ) ≠ 0 := by positivity
  rw [show R (DQ.frac q y) = (p:ℝ) • T (DQ.frac q y) from rfl] at hq
  rw [← inv_smul_smul₀ hn (T (DQ.frac q y)),hq]
  ext i
  simp only [Pi.smul_apply,smul_eq_mul,frac,Nat.cast_mul,div_eq_mul_inv,mul_inv_rev]
  ring

lemma RationalAt.through (h : RationalAt L u) (ht : LowMap B T) :
    RationalAt (B+L) (fun y => T (u y)) := by
  obtain ⟨q,hq,hd,X,hX,hx⟩ := h
  obtain ⟨p,U,hp,he,hu⟩ := ht.action
  exact ⟨p*q,Nat.mul_pos hp hq,denom_prod he hd,fun y => U (X y),
    fun y => by simp only [hX,hu],fun l x y e => Phase.respects U (hx l x y e)⟩

lemma rows_map_integral (S₀ : DK.Frame k) (p : Pt k) :
    ∃ z : Pt k, rowsMap S₀ (asReal p) = asReal z := by
  refine ⟨fun i => ∑ j, S₀.M i j * p j,funext fun i => ?_⟩
  change rowValue (S₀.M i) (asReal p) = _
  simp only [rowValue,asReal,Int.cast_sum,Int.cast_mul]

lemma RationalAt.rows (h : RationalAt L u) (M : DK.Frame d) :
    RationalAt L (fun y => rowsMap M (u y)) := by
  obtain ⟨q,hq,hd,X,hX,hx⟩ := h
  obtain ⟨U,hU⟩ := Phase.additive_lift (rowsMap M) (rows_map_integral M)
  exact ⟨q,hq,hd,fun y => U (X y),fun y => by simp only [hX,Phase.lift_fraction _ U hU],
    fun l x y e => Phase.respects U (hx l x y e)⟩

end DH
end FourTerm
