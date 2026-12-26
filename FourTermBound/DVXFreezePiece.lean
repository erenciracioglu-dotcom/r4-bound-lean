module

public import FourTermBound.DVPieceCount
public import FourTermBound.DVCMean

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DN

namespace DX

lemma cavg_norm {α : Type} (s : Finset α) (f : α → ℂ) :
    ‖cavg s f‖ = ‖∑ i ∈ s, f i‖ / (s.card:ℝ) := by
  rw [cavg,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]

/-- Freezing on a plan. If a factor `τ` of modulus at most one moves by at
most `ε` inside each piece of a plan on `V`, and `g` has modulus at most one,
then some piece keeps the mean of `g` at least as large as the mean of
`τ * g` on `V`, less `n / M` for the points outside the pieces and less `ε`. -/
theorem freeze_piece {n q M : ℕ} {V : Progressions n} (Q : Parts.Plan V q M)
    {τ g : Pt n → ℂ} {ε : ℝ} (hε : 0 ≤ ε)
    (hτ : ∀ z ∈ V.support, ‖τ z‖ ≤ 1) (hg : ∀ z ∈ V.support, ‖g z‖ ≤ 1)
    (hf : ∀ x ∈ Q.starts, ∀ z ∈ (Q.piece x).support, ∀ z' ∈ (Q.piece x).support,
      ‖τ z - τ z'‖ ≤ ε)
    (hpos : (n:ℝ)/M + ε < ‖cavg V.support (fun z => τ z * g z)‖) :
    ∃ x ∈ Q.starts, ‖cavg V.support (fun z => τ z * g z)‖ - (n:ℝ)/M - ε ≤
      ‖cavg (Q.piece x).support g‖ := by
  obtain ⟨y₀,hy₀⟩ := V.present
  have hN : (0:ℝ) < V.support.card := by
    exact_mod_cast Finset.card_pos.mpr ⟨y₀,hy₀⟩
  have h1 : ‖∑ z ∈ V.support \ Q.union, τ z * g z‖ ≤ (n:ℝ)/M * V.support.card := by
    have hb : ∀ z ∈ V.support \ Q.union, ‖τ z * g z‖ ≤ (1:ℝ) := fun z hz => by
      have hz' := (Finset.mem_sdiff.mp hz).1
      rw [norm_mul]
      exact (mul_le_mul (hτ z hz') (hg z hz') (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
    have h0 := norm_sum_le_of_le _ hb
    rw [Finset.sum_const,nsmul_eq_mul,mul_one] at h0
    exact h0.trans Q.omitted
  have h2 : ∀ x ∈ Q.starts, ‖∑ z ∈ (Q.piece x).support, τ z * g z‖ ≤
      ‖∑ z ∈ (Q.piece x).support, g z‖ + ((Q.piece x).support.card:ℝ) * ε := by
    intro x hx
    obtain ⟨z₀,hz₀⟩ := (Q.piece x).present
    have hin := Q.inside hx
    have e : ∑ z ∈ (Q.piece x).support, τ z * g z =
        τ z₀ * ∑ z ∈ (Q.piece x).support, g z +
        ∑ z ∈ (Q.piece x).support, (τ z - τ z₀) * g z := by
      rw [Finset.mul_sum,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun z _ => by ring
    have ha : ‖τ z₀ * ∑ z ∈ (Q.piece x).support, g z‖ ≤
        ‖∑ z ∈ (Q.piece x).support, g z‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hτ z₀ (hin hz₀))
    have hb : ∀ z ∈ (Q.piece x).support, ‖(τ z - τ z₀) * g z‖ ≤ ε := fun z hz => by
      rw [norm_mul]
      calc ‖τ z - τ z₀‖ * ‖g z‖ ≤ ε * 1 :=
            mul_le_mul (hf x hx z hz z₀ hz₀) (hg z (hin hz)) (norm_nonneg _) hε
        _ = ε := mul_one ε
    have hc := norm_sum_le_of_le _ hb
    rw [Finset.sum_const,nsmul_eq_mul] at hc
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add ha hc)
  have hu : ∑ z ∈ Q.union, τ z * g z =
      ∑ x ∈ Q.starts, ∑ z ∈ (Q.piece x).support, τ z * g z :=
    Finset.sum_biUnion Q.distinct
  have h3 : ∑ z ∈ V.support, τ z * g z =
      ∑ z ∈ V.support \ Q.union, τ z * g z +
      ∑ x ∈ Q.starts, ∑ z ∈ (Q.piece x).support, τ z * g z := by
    rw [← hu]
    exact (Finset.sum_sdiff Q.union_sub).symm
  have h4 : ‖∑ z ∈ V.support, τ z * g z‖ ≤ (n:ℝ)/M * V.support.card +
      ∑ x ∈ Q.starts, (‖∑ z ∈ (Q.piece x).support, g z‖ +
        ((Q.piece x).support.card:ℝ) * ε) := by
    rw [h3]
    refine (norm_add_le _ _).trans (add_le_add h1 ?_)
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum h2)
  rw [Finset.sum_add_distrib,← Finset.sum_mul] at h4
  have h5 := mul_le_mul_of_nonneg_right Q.total hε
  have hc : ‖cavg V.support (fun z => τ z * g z)‖ * V.support.card =
      ‖∑ z ∈ V.support, τ z * g z‖ := by
    rw [cavg_norm,div_mul_cancel₀ _ hN.ne']
  obtain ⟨c,hcdef⟩ : ∃ c : ℝ, c = ‖cavg V.support (fun z => τ z * g z)‖ - (n:ℝ)/M - ε :=
    ⟨_,rfl⟩
  have hcpos : 0 < c := by
    rw [hcdef]
    linarith only [hpos]
  have h6 : c * V.support.card ≤ ∑ x ∈ Q.starts, ‖∑ z ∈ (Q.piece x).support, g z‖ := by
    have e : c * V.support.card = ‖cavg V.support (fun z => τ z * g z)‖ * V.support.card -
        (n:ℝ)/M * V.support.card - ε * V.support.card := by
      rw [hcdef]
      ring
    linarith only [e,hc,h4,h5]
  have hne : Q.starts.Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty] at hem
    rw [hem,Finset.sum_empty] at h6
    have h8 : 0 < c * V.support.card := mul_pos hcpos hN
    linarith only [h6,h8]
  have h7 : ∑ x ∈ Q.starts, c * ((Q.piece x).support.card:ℝ) ≤
      ∑ x ∈ Q.starts, ‖∑ z ∈ (Q.piece x).support, g z‖ := by
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left Q.total hcpos.le).trans h6
  obtain ⟨x,hx,hxle⟩ := Finset.exists_le_of_sum_le hne h7
  refine ⟨x,hx,?_⟩
  obtain ⟨z₀,hz₀⟩ := (Q.piece x).present
  have hp : (0:ℝ) < (Q.piece x).support.card := by
    exact_mod_cast Finset.card_pos.mpr ⟨z₀,hz₀⟩
  rw [← hcdef,cavg_norm,le_div_iff₀ hp]
  exact hxle

end DX
end FourTerm
