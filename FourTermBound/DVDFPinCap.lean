module

public import FourTermBound.DVDFPinReserve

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

variable [Fintype β] {f : (β → α) → ℝ}
omit [DecidableEq α] in
lemma Precision.mass_one (h : Precision μ ν X B j) (z : β → α) :
    |mass ν (fun _ => 1) - 1| ≤ exp (-(B^19)) := by
  have hh := h.more ∅ (by simp) (fun _ => 1) (fun _ _ _ => rfl) 1
    (fun _ => le_of_eq abs_one) z
  rwa [constant (fun i => (h.full i).unit),mul_one] at hh

omit [DecidableEq α] in
lemma Precision.mass_cap (h : Precision μ ν X B j) (z : β → α)
    (ha : ∀ x ∈ ν.atoms, a x ≤ 1) : mass ν a ≤ 2 := by
  have hb := h.large
  apply (mass_le ν (g:=fun _ => 1) ha).trans
  linarith only [(abs_le.mp (h.mass_one z)).2,exp_le_one_iff.mpr
    (show -(B^19) ≤ 0 from neg_nonpos.mpr (by positivity))]

lemma count_pins (hb : 100 ≤ B) : ((2*⌈100*B⌉₊:ℕ):ℝ) ≤ B^15 := by
  have hg := pow_le_pow_right₀ (show 1 ≤ B by linarith only [hb]) (by decide : (3:ℕ) ≤ 15)
  push_cast
  have ht := Nat.ceil_lt_add_one (show 0 ≤ 100*B by positivity)
  nlinarith only [hg,ht,hb,mul_le_mul_of_nonneg_right hb (sq_nonneg B),
    mul_le_mul_of_nonneg_right hb (show 0 ≤ B by positivity)]

lemma Precision.capped (h : Precision μ ν X B (j+1)) (s : Finset β) :
    Capped μ ν X s (2*⌈100*B⌉₊) := by
  intro t _ ht w
  by_cases hw : ∀ i ∈ t, w i ∈ (μ i).atoms
  · have hp := h.fix ((Nat.cast_le.mpr ht).trans (count_pins h.large)) hw
    have hh := hp.mass_cap w (a:=fun _ => 1) (fun _ _ => le_rfl)
    simpa only [mass,restricted,mul_one] using hh
  simp [mass,invalid hw]

lemma Precision.peel (h : Precision μ ν X B (j+1)) (s : Finset β) (ha : admissible ν a) :
    Removal μ ν X s B a :=
  Peel.peel h.large (h.capped s) ha


end Peel
end DF.Tensor
end FourTerm
