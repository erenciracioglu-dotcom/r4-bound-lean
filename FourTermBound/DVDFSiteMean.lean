module

public import FourTermBound.DVDFSiteCaps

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

variable {d : Ω → ℝ} {v c l : ℝ}

/-- The information from the leaf for actual, normalized means. -/
structure Bench (μ : β → Measure α) (ν : Measure Ω) (X : Ω → β → α) (a d : Ω → ℝ)
    (s : Finset β) (B c l v : ℝ) : Prop where
  first : admissible ν a
  second : admissible ν d
  value : 0 ≤ v ∧ v ≤ 1
  top : Limit μ ν X a s B (4*l*(v+exp (-(20*B))))
  base : Limit μ ν X d s B (4*(v+exp (-(20*B))))
  signed : ∀ t ⊆ s, t.card ≤ ⌈100*B⌉₊ → ∀ w, (∀ i ∈ t, w i ∈ (μ i).atoms) →
    amount μ ν X a t w - (1+c)*l*amount μ ν X d t w ≤
      l*(-c*v+2*exp (-(20*B))) * amount μ ν X (fun _ => 1) t w

lemma charge (hb : 100 ≤ B) (hc : 0 ≤ c) (hc' : c ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (hl : 0 ≤ l) (he : |M-1| ≤ exp (-(B^19))) :
    l*(-c*v+2*exp (-(20*B))) * M ≤ l*(-c*v+4*exp (-(20*B))) := by
  have hq : exp (-(B^19)) ≤ exp (-(20*B)) := by
    apply exp_monotone
    have hp := pow_le_pow_right₀ (show 1 ≤ B by linarith only [hb]) (by decide : (2:ℕ) ≤ 19)
    nlinarith only [hp,hb]
  have h1 : exp (-(B^19)) ≤ 1/2 := by
    rw [exp_neg,inv_le_comm₀ (exp_pos _) (by norm_num : (0:ℝ)<1/2)]
    norm_num
    have hp : B ≤ B^19 := le_self_pow₀ (by linarith only [hb]) (by decide)
    linarith only [add_one_le_exp (B^19),hp,hb]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hl
  have hcv := mul_le_mul hc' hv' hv zero_le_one
  have hA := mul_le_mul_of_nonneg_left (abs_le.mp (he.trans hq)).1 (mul_nonneg hc hv)
  have hD := mul_le_mul_of_nonneg_left (abs_le.mp (he.trans h1)).2 (exp_pos (-(20*B))).le
  linarith only [hA,hD,mul_le_mul_of_nonneg_right hcv (exp_pos (-(20*B))).le]

lemma Bench.bound (h : Bench μ ν X a d s B c l v) (hp : Precision μ ν X B (j+1))
    (hc : 0 ≤ c) (hc' : c ≤ 1) (hl : 0 ≤ l) (ht : t ⊆ s) (hk : t.card ≤ ⌈100*B⌉₊)
    (hw : ∀ i ∈ t, w i ∈ (μ i).atoms) :
    amount μ ν X a t w - (1+c)*l*amount μ ν X d t w ≤
      l*(-c*v+4*exp (-(20*B))) := by
  have hh := hp.fix ((Nat.cast_le.mpr (show t.card ≤ 2*⌈100*B⌉₊ from by omega)).trans
    (count_pins hp.large)) hw
  exact (h.signed _ ht hk _ hw).trans (charge hp.large hc hc' h.value.1 h.value.2 hl
    (hh.mass_one w))


end Peel
end DF.Tensor
end FourTerm
