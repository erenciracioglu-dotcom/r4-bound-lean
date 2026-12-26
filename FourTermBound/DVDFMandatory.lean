module

public import FourTermBound.DVDFPrimeLabels
public import FourTermBound.DVDFBestPiece

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing DQ
namespace DF.Residues
variable {β : Type} [DecidableEq β] {n m D q r : ℕ} {x z p o : Pt n}
  {t u s : Finset β} {i : β} {w y : β → Pt n} {L : β → ℕ} {B b : ℝ}

variable {Q d : ℕ}

open Tensor.Peel

def ceiling (B : ℝ) := ⌈exp (100*B)⌉₊

def exceptionals (Q D : ℕ) (B : ℝ) :=
  (univ.filter fun i : labels Q => i.val ≤ ⌊B⌋₊) ∪ factors Q D

lemma ceiling_bound (hb : 100 ≤ B) : (ceiling B:ℝ) ≤ exp (101*B) := by
  apply (Nat.ceil_lt_add_one (exp_pos _).le).le.trans
  rw [show 101*B=100*B+B by ring,exp_add]
  have hu : 2 ≤ exp B := by linarith only [add_one_le_exp B,hb]
  nlinarith only [hu,one_le_exp (show 0 ≤ 100*B by positivity)]

lemma few_factors (hd : 0 < d) (he : (d:ℝ) ≤ exp B) (Q : ℕ) :
    ((factors Q d).card:ℝ) ≤ 2*B := by
  have hh : (2:ℝ)^(factors Q d).card ≤ d := by exact_mod_cast factor_count hd (Q:=Q)
  have ht := (two_power _).trans (hh.trans he)
  rw [exp_le_exp] at ht
  linarith only [ht]

lemma few (hb : 100 ≤ B) (hd : 0 < D) (he : (D:ℝ) ≤ exp B) (Q : ℕ) :
    (exceptionals Q D B).card ≤ 2*⌈100*B⌉₊ := by
  have hh : (univ.filter fun i : labels Q => i.val ≤ ⌊B⌋₊).card ≤ ⌊B⌋₊ :=
    (card_le_card_of_injOn (t:=Icc 1 ⌊B⌋₊) (fun i : labels Q => i.val)
      (fun i hi => mem_Icc.mpr ⟨(prime i).pos,(mem_filter.mp hi).2⟩)
      Subtype.val_injective.injOn).trans (by simp)
  apply (card_union_le _ _).trans
  apply (Nat.cast_le (α:=ℝ)).mp
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [hb,Nat.le_ceil (100*B),few_factors hd he Q,(Nat.cast_le.mpr hh).trans
    (Nat.floor_le (show 0 ≤ B by positivity))]

lemma good_prime (hd : 0 < D) {i : labels Q}
    (hi : i ∉ exceptionals Q D B) : B ≤ i.val ∧ D.Coprime (powers Q i) := by
  rw [exceptionals,factors,mem_union,mem_filter,mem_filter] at hi
  have hh : ¬i.val ≤ ⌊B⌋₊ := fun he => hi (Or.inl ⟨mem_univ _,he⟩)
  have ht : ¬i.val ∣ D := fun he => hi (Or.inr
    ⟨mem_univ _,Nat.mem_primeFactors.mpr ⟨prime _,he,hd.ne'⟩⟩)
  exact ⟨(Nat.lt_of_not_ge hh |> fun hn => (Nat.lt_floor_add_one B).trans_le (by exact_mod_cast hn)).le,
    (((prime i).coprime_iff_not_dvd.mpr ht).symm).pow_right _⟩


end DF.Residues
end FourTerm
