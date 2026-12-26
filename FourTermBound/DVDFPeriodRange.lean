module

public import FourTermBound.DVDFMandatory
public import FourTermBound.DVDFPairSubsets

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing DQ
namespace DF.Residues
variable {β : Type} {n m D q r : ℕ} {x z p o : Pt n}
  {t u s : Finset β} {i : β} {w y : β → Pt n} {L : β → ℕ} {B b : ℝ}

variable {Q d : ℕ}

open Tensor.Peel

open Tensor.Link
variable [Fintype β]

def periods (L : β → ℕ) (B : ℝ) :=
  (shortSets univ ⌈B^16⌉₊).image (period L) ∪ Icc 1 (ceiling B)

lemma listed (L : β → ℕ) (hk : t.card ≤ ⌈B^16⌉₊) :
    period L t ∈ periods L B :=
  mem_union_left _ (mem_image_of_mem _ (mem_short.mpr ⟨subset_univ _,hk⟩))

lemma listed_pos (h : System L) (hd : d ∈ periods L B) : 0 < d := by
  rcases mem_union.mp hd with he|he
  · obtain ⟨t,_,rfl⟩ := mem_image.mp he
    exact h.period_pos _
  exact (mem_Icc.mp he).1

lemma below_size (hb : 100 ≤ B) (hd : 0 < d) (hq : d ≤ ceiling B) (Q : ℕ) :
    (factors Q d).card ≤ ⌈B^16⌉₊ := by
  apply (Nat.cast_le (α:=ℝ)).mp
  apply (few_factors hd ((Nat.cast_le.mpr hq).trans (ceiling_bound hb)) _).trans
  apply le_trans _ (Nat.le_ceil _)
  apply le_trans _ (pow_le_pow_right₀ (show 1 ≤ B by linarith only [hb])
    (by decide : (3:ℕ) ≤ 16))
  nlinarith only [hb,mul_le_mul_of_nonneg_right hb (sq_nonneg B)]

lemma period_range (hb : 100 ≤ B)
    (hd : d ∈ periods (powers (ceiling B)) B) :
    ∃ t : Finset (labels (ceiling B)), t.card ≤ ⌈B^16⌉₊ ∧ d ∣ period (powers (ceiling B)) t := by
  rcases mem_union.mp hd with he|he
  · obtain ⟨t,ht,rfl⟩ := mem_image.mp he
    exact ⟨t,(mem_short.mp ht).2,dvd_refl _⟩
  obtain ⟨hp,hh⟩ := mem_Icc.mp he
  exact ⟨_,below_size hb hp hh _,factor_cover hp hh⟩

lemma count_le (hb : 100 ≤ B) : (⌈B^16⌉₊:ℝ) ≤ 2*B^16 := by
  linarith only [Nat.ceil_lt_add_one (show 0 ≤ B^16 by positivity),
    one_le_pow₀ (show 1 ≤ B by linarith only [hb]) (n:=16)]

lemma period_room (hb : 1000 ≤ B) (t : Finset (labels (ceiling B)))
    (hk : t.card ≤ ⌈B^16⌉₊) : (period (powers (ceiling B)) t:ℝ) ≤ exp (B^18) := by
  have hu : 100 ≤ B := by linarith only [hb]
  rw [period,Nat.cast_prod]
  apply le_trans _ (show ∏ _i ∈ t, exp (101*B) ≤ exp (B^18) from by
    rw [prod_const,← exp_nat_mul,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hk).trans (count_le hu))
      (show 0 ≤ 101*B by positivity),mul_le_mul_of_nonneg_right
      (show 202 ≤ B by linarith only [hb]) (show 0 ≤ B^17 by positivity)])
  exact prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ =>
    (Nat.cast_le.mpr (power_bound i)).trans (ceiling_bound hu)


end DF.Residues
end FourTerm
