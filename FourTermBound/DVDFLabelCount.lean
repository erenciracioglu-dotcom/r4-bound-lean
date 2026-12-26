module

public import FourTermBound.DVDFReadLeaf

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

open Tensor Tensor.Peel DE.Branch DI DI.Sample
variable {V : Progressions n} {a d : Pt n → ℝ} {l c v : ℝ}

attribute [local irreducible] npowRec

omit [DecidableEq β] in
lemma System.count (h : System L) (t : Finset β) {R : ℝ}
    (hh : (period L t:ℝ) ≤ exp R) : (t.card:ℝ) ≤ 2*R := by
  have he : (2:ℕ)^t.card ≤ period L t := by
    rw [← prod_const]
    exact prod_le_prod (fun i _ => h.large i)
  have hf : (2:ℝ)^t.card ≤ (period L t:ℝ) := by exact_mod_cast he
  have ht := (two_power _).trans (hf.trans hh)
  rw [exp_le_exp] at ht
  linarith only [ht]

lemma label_room (hb : 100 ≤ b) : 2*refScale b^34 ≤ scalarCost b^13 := by
  apply le_trans _ (pow_le_pow_left₀ (by positivity) (cost_low hb) 13)
  apply (mul_le_mul_of_nonneg_right (show 2 ≤ b by linarith only [hb])
    (show 0 ≤ refScale b^34 by positivity)).trans
  rw [refScale,← pow_mul,← pow_succ',← pow_mul]
  exact pow_le_pow_right₀ (by linarith only [hb]) (by decide)

omit [DecidableEq β] in
lemma Family.leaf_count (h : Family L (scalarCost b)) (hb : 100 ≤ b)
    (hc : Local V b c l a d (ask L (scalarCost b) s) (period L t) p) :
    (t.card:ℝ) ≤ scalarCost b^13 :=
  (h.count t hc.regular.cost).trans (label_room hb)


end DF.Residues
end FourTerm
