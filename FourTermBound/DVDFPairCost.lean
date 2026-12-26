module

public import FourTermBound.DVDFJoinedOrder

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

lemma sum_energy (μ : β → Measure α) (m : Measure Ω) (X : Ω → β → α)
    (a : Ω → ℝ) (H : (κ → β) → Prop) (z : β → α) (w : κ → β × α) :
    (∑ v, if H v then energy μ m X a z v else 0) =
      sectionSum μ (array μ m X a H) univ w := by
  rw [sectionSum,unbundle μ _ w (fun v => z ∘ v)]
  apply sum_congr rfl
  intro v _
  by_cases hv : H v
  · simp only [energy,array_read,ite_eq_left hv]
  simp only [array_read,ite_eq_right hv,zero_pow (by decide : (2:ℕ) ≠ 0),zero_total]

theorem sum_terms (hm : ∀ i, Full (μ i)) (hc : 0 < c)
    (hs : ∀ i ∈ s, Contracts (μ i) (ν i) (K i) c) (hH : legal s H)
    (m : Measure Ω) (X : Ω → β → α) (a : Ω → ℝ)
    (n : Measure Ξ) (Y : Ξ → β → δ) (b : Ξ → ℝ)
    (z : β → α) (y : β → δ) (w : κ → β × α) (u : κ → β × δ) :
    ∑ v, |if H v then term μ ν K m X a n Y b z y v else 0| ≤
      c^Fintype.card κ*(sectionSum μ (array μ m X a H) univ w +
        sectionSum ν (array ν n Y b H) univ u)/2 := by
  rw [← sum_energy μ m X a H z w,← sum_energy ν n Y b H y u,← sum_add_distrib,
    mul_sum,div_eq_mul_inv,sum_mul]
  apply sum_le_sum
  intro v _
  by_cases hv : H v
  · simp only [ite_eq_left hv,← div_eq_mul_inv]
    exact term_bound hm hc (fun j => hs _ ((hH v hv).2 j)) m X a n Y b z y
  simp [hv]

/-- High orders do not need any small-marginal hypothesis on either
weighted measure. Keep the two energies separate. -/
theorem high_pair {C D : ℝ} (hm : Accuracy μ m X B) (hn : Accuracy ν n Y B)
    (hk : (Fintype.card κ:ℝ) ≤ 2*B^16) (z : β → α) (y : β → δ)
    (hm' : Close μ m X ⌊B^17⌋₊ (exp (-(B^19))))
    (hn' : Close ν n Y ⌊B^17⌋₊ (exp (-(B^19))))
    (ha : mass m a ≤ exp (B^2)) (hb : mass n b ≤ exp (B^2))
    (ha' : ∀ x ∈ m.atoms, 0 ≤ a x ∧ a x ≤ C) (hb' : ∀ x ∈ n.atoms, 0 ≤ b x ∧ b x ≤ D)
    (hc : 0 < c) (hs : ∀ i ∈ s, Contracts (μ i) (ν i) (K i) c)
    (hH : legal s H) (hu : Unique H) :
    ∑ v, |if H v then term μ ν K m X a n Y b z y v else 0| ≤ c^Fintype.card κ*
      (C*mass m a + exp (-(B^19)/2) + (D*mass n b + exp (-(B^19)/2)))/2 := by
  by_cases hex : ∃ v, H v
  · obtain ⟨v,_⟩ := hex
    apply (sum_terms hm.full hc hs hH m X a n Y b z y (join v (z ∘ v)) (join v (y ∘ v))).trans
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add (hm.bessel hk hm' ha ha' hH hu _ z) (hn.bessel hk hn' hb hb' hH hu _ y))
        (by positivity)) (by norm_num)
  push Not at hex
  simp only [ite_eq_right (hex _),abs_zero,sum_const_zero]
  have hx (m : Measure Ω) (a : Ω → ℝ) (C : ℝ)
      (ha : ∀ x ∈ m.atoms, 0 ≤ a x ∧ a x ≤ C) : 0 ≤ C*mass m a := by
    rw [← weight_move,mass]
    exact sum_nonneg fun x hx => mul_nonneg (m.pos x hx)
      (mul_nonneg ((ha x hx).1.trans (ha x hx).2) (ha x hx).1)
  have h1 := hx m a C ha'
  have h2 : 0 ≤ D*mass n b := by
    rw [← weight_move,mass]
    exact sum_nonneg fun x hx => mul_nonneg (n.pos x hx)
      (mul_nonneg ((hb' x hx).1.trans (hb' x hx).2) (hb' x hx).1)
  positivity

end DF.Tensor
end FourTerm
