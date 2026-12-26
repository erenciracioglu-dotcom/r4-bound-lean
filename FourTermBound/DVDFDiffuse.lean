module

public import FourTermBound.DVDFTailPrice

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DF.Tensor
open Function
variable {α β δ κ Ω Ξ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq δ]
  [Fintype κ] [DecidableEq κ] [Fintype β]
  {μ : β → Measure α} {ν : β → Measure δ} {K : β → δ → Measure α}
  {m : Measure Ω} {n : Measure Ξ} {X : Ω → β → α} {Y : Ξ → β → δ}
  {a : Ω → ℝ} {b : Ξ → ℝ} {s : Finset β} {B c : ℝ} {k : ℕ}
  {H : (κ → β) → Prop} {v : κ → β}

variable {r : ℕ}

structure Diffuse (μ : β → Measure α) (m : Measure Ω) (X : Ω → β → α)
    (a : Ω → ℝ) (s : Finset β) (B : ℝ) : Prop where
  accuracy : Accuracy μ m X B
  all : Close μ m X ⌊B^17⌋₊ (exp (-(B^19)))
  caps : ∀ x ∈ m.atoms, 0 ≤ a x ∧ a x ≤ exp (100*B)
  small : Small μ m X a s ⌈100*B⌉₊

lemma Diffuse.bound (h : Diffuse μ m X a s B) (z : β → α) : mass m a ≤ 1 :=
  (mass_le m (fun _ _ => le_abs_self _)).trans (h.small.abs_bound z)

lemma Diffuse.large (h : Diffuse μ m X a s B) : ∀ x ∈ m.atoms, |a x| ≤ exp (B^2) := by
  intro x hx
  rw [abs_of_nonneg (h.caps x hx).1]
  exact (h.caps x hx).2.trans (exp_monotone (by nlinarith only [h.accuracy.large]))

lemma Diffuse.less (h : Diffuse μ m X a s B) (hk : (k:ℝ) ≤ 100*B) :
    Small μ m X a s k := fun t ht he =>
  h.small t ht (he.trans (Nat.cast_le.mp (hk.trans (Nat.le_ceil _))))

lemma diffuse_level (hm : Diffuse μ m X a s B) (hn : Diffuse ν n Y b s B)
    (hk : (Fintype.card κ:ℝ) ≤ 2*B^16) (z : β → α) (y : β → δ)
    (hc : ∀ i ∈ s, Contracts (μ i) (ν i) (K i) ((B^16)⁻¹))
    (hH : legal s H) (hu : Unique H) :
    ∑ v, |if H v then term μ ν K m X a n Y b z y v else 0| ≤
      damping B ^ Fintype.card κ + 2*exp (-(100*B)) := by
  have hB := hm.accuracy.large
  by_cases ht : (Fintype.card κ:ℝ) ≤ 100*B
  · apply le_trans _ (le_add_of_nonneg_right (by positivity))
    exact low_pair hm.accuracy hn.accuracy (ht.trans (by nlinarith only [hB])) z y
      (hm.less ht) hm.large (hn.less ht) hn.large hc rfl hH
  have hg : 1 ≤ exp (B^2) := one_le_exp (sq_nonneg _)
  apply (high_pair hm.accuracy hn.accuracy hk z y hm.all hn.all ((hm.bound z).trans hg)
    ((hn.bound y).trans hg) hm.caps hn.caps (by positivity) hc hH hu).trans
  apply le_trans _ (le_add_of_nonneg_left (pow_nonneg (damp_bound hB).1 _))
  have hε : exp (-(B^19)/2) ≤ exp (100*B) := exp_monotone (by
    linarith only [hB,show 0 ≤ B^19 by positivity])
  have he : exp (100*B)*mass m a + exp (-(B^19)/2) +
      (exp (100*B)*mass n b + exp (-(B^19)/2)) ≤ 4*exp (100*B) := by
    linarith only [hε,mul_le_of_le_one_right (exp_pos (100*B)).le (hm.bound z),
      mul_le_of_le_one_right (exp_pos (100*B)).le (hn.bound y)]
  linarith only [high_gain hB (le_of_not_ge ht),
    mul_le_mul_of_nonneg_left he (show 0 ≤ ((B^16)⁻¹)^Fintype.card κ by positivity)]

end DF.Tensor
end FourTerm
