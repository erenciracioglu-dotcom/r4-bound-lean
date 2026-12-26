module

public import FourTermBound.DVSlicesNet
public import FourTermBound.DVCMean

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DP
open Grid DI
variable {I : Box} {b t δ : ℝ} {V : Progressions I.n}


variable {α β : Type} {s u : Finset α} {M ε r : ℝ} {g : α → ℂ}

lemma restore (hs : s.Nonempty) (hu : u.Nonempty) (h : u ⊆ s)
    (hm : 0 ≤ M) (he : 0 ≤ ε) (hc : (1-ε/2)*s.card ≤ (u.card:ℝ))
    (hg : ∀ x ∈ s, ‖g x‖ ≤ M) :
    ‖cavg s g‖ ≤ ‖cavg u g‖ + ε*M := by
  have hp : 0 < (s.card:ℝ) := by exact_mod_cast card_pos.mpr hs
  have hq : 0 < (u.card:ℝ) := by exact_mod_cast card_pos.mpr hu
  have hd : ‖∑ i ∈ s \ u, g i‖ ≤ ((s.card:ℝ)-u.card)*M := by
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum fun i hi => hg i (mem_sdiff.mp hi).1).trans
    rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset h,Nat.cast_sub (card_le_card h)]
  have h₁ : ‖∑ i ∈ u, g i‖ = ‖cavg u g‖ * u.card := by
    rw [cavg,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hq,div_mul_cancel₀ _ hq.ne']
  have h₂ : (s.card:ℝ)-u.card ≤ ε*s.card := by linarith only [hc,mul_nonneg he hp.le]
  rw [cavg,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,div_le_iff₀ hp,← sum_sdiff h]
  apply (norm_add_le _ _).trans
  rw [h₁]
  have hh := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card h))
    (norm_nonneg (cavg u g))
  linarith only [hd,hh,mul_le_mul_of_nonneg_right h₂ hm]

lemma fraction (hv : Slice b I V) :
    (I.sites.card:ℝ) ≤ exp (I.n*b)*V.support.card := by
  rw [I.card,Nat.cast_prod,support_card]
  have he (i) : (I.H i:ℝ) ≤ exp b * (V.len i:ℝ) := by
    have h := hv.length i
    rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),mul_comm _ (exp b)] at h
    exact h
  have ht := prod_le_prod₀ (s:=univ) (fun i _ => Nat.cast_nonneg (α:=ℝ) (I.H i)) (fun i _ => he i)
  rwa [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,← exp_nat_mul] at ht

lemma magnify (hv : Slice b I V) {l : Pt I.n → ℝ} (hl : ∀ x ∈ I.sites, 0 ≤ l x) :
    avg V.support l ≤ exp (I.n*b)*avg I.sites l := by
  have hp : 0 < (I.sites.card:ℝ) := by exact_mod_cast I.card_pos
  have hq : 0 < (V.support.card:ℝ) := by exact_mod_cast card_pos.mpr V.present
  have hs := sum_le_sum_of_subset_of_nonneg hv.subset (fun i hi _ => hl i hi)
  rw [avg,avg,← mul_div_assoc,div_le_div_iff₀ hq hp]
  apply (mul_le_mul_of_nonneg_right hs hp.le).trans
  rw [mul_assoc,← mul_left_comm]
  exact mul_le_mul_of_nonneg_left (fraction hv) (sum_nonneg hl)

end DP
end FourTerm
