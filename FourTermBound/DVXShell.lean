module

public import FourTermBound.DVXNine

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Matrix
namespace DX
open DG DC
variable {d : ℕ} {m : Fin d → ℕ}

/-- A point of the box plus a point of twice the box is in three times
the box. -/
lemma box_add3 {v l : Pt d} (hv : v ∈ Progression.box m 1) (hl : l ∈ Progression.box m 2) :
    v + l ∈ Progression.box m 3 := by
  apply Progression.mem.mpr
  intro i
  have h1 := Progression.mem.mp hv i
  have h2 := Progression.mem.mp hl i
  have h3 : |((v + l) i : ℝ)| ≤ |(v i:ℝ)| + |(l i:ℝ)| := by
    rw [Pi.add_apply,Int.cast_add]
    exact abs_add_le _ _
  linarith only [h1,h2,h3]

/-- The slightly larger box has at most `(1+s)^d` times as many points as
the box. -/
lemma shell_card (m : Fin d → ℕ) {s : ℝ} (hs : 0 ≤ s) :
    ((Progression.box m (1+s)).card : ℝ) ≤ (1+s)^d * (Progression.box m 1).card := by
  have hcoord (i : Fin d) :
      ((Icc (-⌊(1+s)*(m i:ℝ)⌋) ⌊(1+s)*(m i:ℝ)⌋).card : ℝ) ≤ (1+s)*(2*(m i:ℝ)+1) := by
    have hm0 : (0:ℝ) ≤ m i := Nat.cast_nonneg _
    have hk0 : 0 ≤ ⌊(1+s)*(m i:ℝ)⌋ :=
      Int.floor_nonneg.mpr (mul_nonneg (by linarith only [hs]) hm0)
    have hfl := Int.floor_le ((1+s)*(m i:ℝ))
    have e : ((Icc (-⌊(1+s)*(m i:ℝ)⌋) ⌊(1+s)*(m i:ℝ)⌋).card : ℤ) =
        2*⌊(1+s)*(m i:ℝ)⌋+1 := by
      rw [Int.card_Icc,Int.toNat_of_nonneg (by omega)]
      ring
    have eR : ((Icc (-⌊(1+s)*(m i:ℝ)⌋) ⌊(1+s)*(m i:ℝ)⌋).card : ℝ) =
        2*(⌊(1+s)*(m i:ℝ)⌋:ℝ)+1 := by
      exact_mod_cast e
    rw [eR]
    linarith only [hfl,hs]
  have hL : ((Progression.box m (1+s)).card : ℝ) =
      ∏ i, ((Icc (-⌊(1+s)*(m i:ℝ)⌋) ⌊(1+s)*(m i:ℝ)⌋).card : ℝ) := by
    unfold Progression.box
    rw [Fintype.card_piFinset,Nat.cast_prod]
  have hR : ((Progression.box m 1).card : ℝ) = ∏ i, (2*(m i:ℝ)+1) := by
    rw [box_card_one,Nat.cast_prod]
    exact prod_congr rfl fun i _ => by
      rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  rw [hL,hR]
  calc ∏ i, ((Icc (-⌊(1+s)*(m i:ℝ)⌋) ⌊(1+s)*(m i:ℝ)⌋).card : ℝ)
      ≤ ∏ i, ((1+s)*(2*(m i:ℝ)+1)) :=
        Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => hcoord i)
    _ = (1+s)^d * ∏ i, (2*(m i:ℝ)+1) := by
        rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]

/-- The box has at least the share `1 - d s` of the points of the slightly
larger box. -/
lemma shell_loss (m : Fin d → ℕ) {s : ℝ} (hs : 0 ≤ s) :
    (1 - (d:ℝ)*s) * ((Progression.box m (1+s)).card : ℝ) ≤ (Progression.box m 1).card := by
  have h1 := shell_card m hs
  have hc1 : (0:ℝ) ≤ (Progression.box m 1).card := Nat.cast_nonneg _
  have hc : (0:ℝ) ≤ (Progression.box m (1+s)).card := Nat.cast_nonneg _
  by_cases hneg : 1 - (d:ℝ)*s ≤ 0
  · exact (mul_nonpos_iff.mpr (Or.inr ⟨hneg,hc⟩)).trans hc1
  · have hpos : 0 < 1 - (d:ℝ)*s := not_le.mp hneg
    have h1s : (0:ℝ) ≤ 1+s := by linarith only [hs]
    have he0 : 1 + s ≤ exp s := by linarith only [add_one_le_exp s]
    have he1 : (1+s)^d ≤ exp ((d:ℝ)*s) := by
      have h2 := pow_le_pow_left₀ h1s he0 d
      rwa [← exp_nat_mul] at h2
    have he2 : 1 - (d:ℝ)*s ≤ exp (-((d:ℝ)*s)) := by
      linarith only [add_one_le_exp (-((d:ℝ)*s))]
    calc (1 - (d:ℝ)*s) * ((Progression.box m (1+s)).card : ℝ)
        ≤ (1 - (d:ℝ)*s) * ((1+s)^d * (Progression.box m 1).card) :=
          mul_le_mul_of_nonneg_left h1 hpos.le
      _ ≤ exp (-((d:ℝ)*s)) * (exp ((d:ℝ)*s) * (Progression.box m 1).card) :=
          mul_le_mul he2 (mul_le_mul_of_nonneg_right he1 hc1)
            (mul_nonneg (pow_nonneg h1s _) hc1) (exp_pos _).le
      _ = (Progression.box m 1).card := by
          rw [← mul_assoc,← exp_add,neg_add_cancel,exp_zero,one_mul]

end DX
end FourTerm
