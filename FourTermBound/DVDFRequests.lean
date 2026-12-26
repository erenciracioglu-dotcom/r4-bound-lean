module

public import FourTermBound.DVDFUniformLaw
public import FourTermBound.DVDFControl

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

def allowance (B : ℝ) := 2*⌈100*B⌉₊

/-- Each split observes entire new labels. -/
def ask (L : β → ℕ) (B : ℝ) (s : Finset β) (D q : ℕ) :=
  ∃ u ⊆ s, u.card ≤ allowance B ∧ q = period L u ∧ D.Coprime q

structure Family (L : β → ℕ) (B : ℝ) : Prop extends System L where
  length : ∀ i, (L i:ℝ) ≤ exp (101*B)

lemma allowance_bound (hB : 100 ≤ B) : (allowance B:ℝ) ≤ 202*B := by
  rw [allowance,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [hB,Nat.ceil_lt_add_one (show 0 ≤ 100*B by positivity)]

omit [DecidableEq β] in
lemma Family.bound (h : Family L B) (t : Finset β) :
    (period L t:ℝ) ≤ exp (t.card*(101*B)) := by
  rw [period,Nat.cast_prod,exp_nat_mul,← prod_const]
  exact prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => h.length i)

omit [DecidableEq β] in
lemma Family.short (h : Family L (scalarCost b)) (hb : 100 ≤ b)
    (hk : t.card ≤ allowance (scalarCost b)) : (period L t:ℝ) ≤ exp (refScale b^6) := by
  have hp := hb.trans (cost_grows hb)
  apply (h.bound t).trans
  apply exp_monotone
  apply le_trans _ (query_room hb)
  have he : 20402 ≤ b^10000 := by
    apply (show (20402:ℝ) ≤ 100^3 by norm_num).trans
    exact (pow_le_pow_left₀ (by norm_num) hb _).trans
      (pow_le_pow_right₀ (by linarith only [hb]) (by decide))
  linarith only [mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hk).trans (allowance_bound hp))
    (show 0 ≤ 101*scalarCost b by positivity),mul_le_mul_of_nonneg_right he (sq_nonneg (scalarCost b))]

lemma Family.allowed (h : Family L (scalarCost b)) (hb : 100 ≤ b)
    (hu : u ⊆ s \ t) (hk : u.card ≤ allowance (scalarCost b)) :
    Allowed (refScale b) (ask L (scalarCost b) s) (period L t) (period L u) :=
  ⟨h.period_pos _,h.short hb hk,u,hu.trans sdiff_subset,hk,rfl,
    h.disjoint (disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp (hu hj)).2 hi)⟩

lemma Family.read (h : Family L B)
    (he : Allowed b (ask L B s) (period L t) q) :
    ∃ u ⊆ s \ t, u.card ≤ allowance B ∧ q = period L u := by
  obtain ⟨u,hu,hk,rfl,hc⟩ := he.2.2
  exact ⟨u,fun _ hi => mem_sdiff.mpr ⟨hu hi,fun hj => disjoint_left.mp (h.away hc) hj hi⟩,hk,rfl⟩


end DF.Residues
end FourTerm
