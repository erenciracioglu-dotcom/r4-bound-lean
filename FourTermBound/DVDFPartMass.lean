module

public import FourTermBound.DVDFPinCap

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DF.Tensor
open Function
variable {α β κ Ω : Type} [DecidableEq α] [DecidableEq β]
  {μ : β → Measure α} {ν : Measure Ω} {a : Ω → ℝ} {X : Ω → β → α}
  {s t : Finset β} {i : β} {k q : ℕ} {C L R ε : ℝ}

namespace Peel
variable {u : Finset β} {w y z : β → α} {x : Ω} {r j : ℕ} {B M : ℝ}

def prob (μ : β → Measure α) (t : Finset β) (w : β → α) :=
  ∏ i ∈ t, (μ i).mass (w i)

omit [DecidableEq α] [DecidableEq β] in
lemma prob_pos (h : ∀ i, Full (μ i)) (hw : ∀ i ∈ t, w i ∈ (μ i).atoms) :
    0 < prob μ t w := prod_pos fun i hi => (h i).pos _ (hw i hi)

omit [DecidableEq β] in
lemma prob_cancel (h : ∀ i, Full (μ i)) (hw : ∀ i ∈ t, w i ∈ (μ i).atoms)
    (ha : agrees X t w x) : prob μ t w*cylinder μ X t w x = 1 := by
  rw [prob,cylinder,← prod_mul_distrib]
  exact prod_eq_one fun i hi => by
    rw [spike,ite_eq_left (And.intro (hw _ hi) (ha _ hi)),mul_inv_cancel₀ ((h i).pos _ (hw i hi)).ne']

omit [DecidableEq β] in
lemma part_eq (h : ∀ i, Full (μ i)) (hw : ∀ i ∈ t, w i ∈ (μ i).atoms)
    (a : Ω → ℝ) (X : Ω → β → α) (x : Ω) :
    part X a t w x = prob μ t w*(a x*cylinder μ X t w x) := by
  by_cases ha : agrees X t w x
  · rw [part,ite_eq_left ha,mul_left_comm,prob_cancel h hw ha,mul_one]
  rw [part,ite_eq_right ha,missed ha,mul_zero,mul_zero]

omit [DecidableEq β] in
lemma mass_part (h : ∀ i, Full (μ i)) (hw : ∀ i ∈ t, w i ∈ (μ i).atoms)
    (ν : Measure Ω) (a : Ω → ℝ) (X : Ω → β → α) :
    mass ν (part X a t w) = prob μ t w*amount μ ν X a t w := by
  rw [exact_amount,← weight_move]
  exact congrArg (mass ν) (funext (part_eq h hw a X))

omit [DecidableEq α] [DecidableEq β] in
lemma prob_bound (hc : ∀ i, ∀ x ∈ (μ i).atoms, exp (-(B^2)) ≤ (μ i).mass x)
    (hw : ∀ i ∈ t, w i ∈ (μ i).atoms) :
    exp (-(t.card*B^2)) ≤ prob μ t w := by
  rw [← mul_neg,exp_nat_mul]
  exact (prod_const (s:=t) (exp (-(B^2)))).symm.le.trans
    (prod_le_prod₀ (fun _ _ => (exp_pos _).le) fun i hi => hc i _ (hw i hi))


end Peel
end DF.Tensor
end FourTerm
