module

public import FourTermBound.DVCounted
public import FourTermBound.DVAlignError
public import FourTermBound.DVAlignRound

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

lemma combined_cost {Q : Fin a → ℕ} (hb : 100 ≤ b) (ha : (a:ℝ) ≤ b)
    (hq : ∀ i, (Q i:ℝ) ≤ exp (b^33)) :
    ((∏ i, Q i : ℕ):ℝ) ≤ exp (b^150) := by
  rw [Nat.cast_prod]
  apply le_trans (prod_mono univ _ _ (fun _ => Nat.cast_nonneg _) hq)
  rw [prod_const,card_univ,Fintype.card_fin,← exp_nat_mul,exp_le_exp]
  apply le_trans (mul_le_mul_of_nonneg_right ha (show 0 ≤ b^33 by positivity))
  rw [← pow_succ']
  exact pow_le_pow_right₀ (by linarith only [hb]) (by decide)

/-- One matrix and one denominator work for all significant Fourier
coefficients, even allowing different covariant coefficients at the same row. -/
theorem align_all (h : Input C b R U F N) (hb : 100 ≤ b) (hl : 0 < l) (g : Orbit n d k) :
    ∃ (q : ℕ) (A : Fin k → Vec a), 0 < q ∧ (q:ℝ) ≤ exp (b^150) ∧
      ∀ u ν, Observed R U F g b (b^12) u ν → Aligned N b q A u ν := by
  obtain ⟨P,hp⟩ := spans h g
  choose K hk using hp.common h hb
  let Q (i : Fin a) := denom P (K i) U
  have hq (i) : 0 < Q i := (hk i).denom_pos hp
  have hQ : 0 < ∏ i, Q i := prod_pos fun i _ => hq i
  have hs (i) : (Q i:ℝ) ≤ exp (b^33) := (hk i).denom_le hp h hb
  refine ⟨∏ i, Q i,P.A,hQ,combined_cost hb h.axes hs,fun u ν ho i => ?_⟩
  exact enlarge (hq i) hQ (dvd_prod_of_mem Q (mem_univ _))
    (realign hb (h.scales i) (hq i) (hs i) (hp.approx h hb hl ho i) ((hk i).error hp h hb ho))

theorem modulus (hc : 100000 ≤ C) : Modulus C := by
  intro n a l d k b R U F g N M _ha hl h _hm E
  obtain ⟨q,A,hq,hq',he⟩ := align_all h (h.big hc) hl g
  exact ⟨q,A,hq,hq',fun u hu _ hm => he _ _ (Observed.of_mem (E.modes u hu) hm)⟩

/-- The simultaneous profile comparison of DJ (1) on the actual product blocks. -/
theorem comparison (hc : 100000 ≤ C) : Comparison C :=
  comparison_of_spectra (by omega) (Fejer.vertical (by omega)) (counting hc) (modulus hc)

end DJ

variable {C : ℕ} {c δ : ℝ}

/-- Only the forward argument through DT remains an analytic hypothesis here. -/
theorem forward_conditional (hC : 100000 ≤ C) (hc : 0 < c) (hc' : c ≤ 1/4)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (forward : ToDT C c δ) : Claim :=
  dk_conditional (by omega : 100 ≤ C) hc hc' hδ hδ' (DJ.comparison hC) forward

end FourTerm
