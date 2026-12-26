module

public import FourTermBound.DVXSquareBox
public import FourTermBound.DVXAffineAtom

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
open scoped ComplexConjugate
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DX
open DG Cubes Cubes.Count

/-- The conjugate of a character of the padded group, read on the box, is an
exponential phase in the site variables. -/
lemma conj_character_phase (I : Box) (ξ : Padded I) :
    Phase I.n (fun x => conj ((pairing I).χ ξ (pad I x))) := by
  refine ⟨fun i => -(frequency I ξ i),fun x => ?_⟩
  show conj ((pairing I).χ ξ (pad I x)) = wave (∑ i, -(frequency I ξ i) * (x i : ℝ))
  rw [character_pad,← wave.neg]
  congr 1
  unfold form
  rw [zero_add,← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by ring

/-- A Fourier coefficient of a zero extension is a mean over the box. -/
lemma coeff_lift (I : Box) (g : Pt I.n → ℂ) (ξ : Padded I) :
    (pairing I).coeff (lift I g) ξ =
      ((I.sites.card : ℂ) / (Fintype.card (Padded I) : ℂ)) *
        cavg I.sites (fun x => g x * conj ((pairing I).χ ξ (pad I x))) := by
  have h1 : (I.sites.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr I.card_pos.ne'
  rw [coeff_eq,lift_sum I g (fun u => conj ((pairing I).χ ξ u))]
  unfold cavg
  rw [Complex.ofReal_natCast,div_mul_div_comm,mul_comm (I.sites.card : ℂ) _,
    mul_div_mul_right _ _ h1]

lemma coeff_lift_le (I : Box) (g : Pt I.n → ℂ) {θ : ℝ}
    (h : ∀ χ, Phase I.n χ → ‖cavg I.sites (fun x => g x * χ x)‖ ≤ θ) (ξ : Padded I) :
    ‖(pairing I).coeff (lift I g) ξ‖ ≤
      ((I.sites.card : ℝ) / (Fintype.card (Padded I) : ℝ)) * θ := by
  rw [coeff_lift,norm_mul,norm_div,Complex.norm_natCast,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (h _ (conj_character_phase I ξ))
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

lemma lift_norm_sq (I : Box) (g : Pt I.n → ℂ) (u : Padded I) :
    ‖lift I g u‖^2 = ∑ x ∈ I.sites, if pad I x = u then ‖g x‖^2 else 0 := by
  by_cases hu : ∃ x ∈ I.sites, pad I x = u
  · obtain ⟨x₀,hx₀,rfl⟩ := hu
    rw [lift_pad I g hx₀,sum_eq_single x₀]
    · simp only [↓reduceIte]
    · intro s hs hne
      simp only [show ¬ (pad I s = pad I x₀) from fun he => hne (pad_inj hs hx₀ he),
        ↓reduceIte]
    · exact fun h => absurd hx₀ h
  · have hz : ∀ x ∈ I.sites, ¬ (pad I x = u) := fun x hx he => hu ⟨x,hx,he⟩
    have h0 : lift I g u = 0 := by
      unfold lift
      exact sum_eq_zero fun x hx => by simp only [hz x hx,↓reduceIte]
    rw [h0,norm_zero,zero_pow two_ne_zero]
    exact (sum_eq_zero fun x hx => by simp only [hz x hx,↓reduceIte]).symm

lemma lift_power (I : Box) (g : Pt I.n → ℂ) (hg : ∀ x ∈ I.sites, ‖g x‖ ≤ 1) :
    Pairing.power (lift I g) ≤ (I.sites.card : ℝ) / (Fintype.card (Padded I) : ℝ) := by
  have hsum : ∑ u, ‖lift I g u‖^2 = ∑ x ∈ I.sites, ‖g x‖^2 := by
    simp only [lift_norm_sq]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    simp only [sum_ite_eq,mem_univ,ite_true]
  unfold Pairing.power avg
  rw [hsum,card_univ]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  calc ∑ x ∈ I.sites, ‖g x‖^2 ≤ ∑ _x ∈ I.sites, (1:ℝ) := sum_le_sum fun x hx => by
        have h1 := hg x hx
        have h0 := norm_nonneg (g x)
        nlinarith only [h1,h0]
    _ = I.sites.card := by rw [sum_const,nsmul_eq_mul,mul_one]

/-- The average over the parallelograms of a box of a product of four functions
is small when the two outer functions have small correlation with every phase. -/
theorem box_square_bound (I : Box) (g₀ g₁ g₂ g₃ : Pt I.n → ℂ) {θ₀ θ₃ : ℝ}
    (hb₁ : ∀ x ∈ I.sites, ‖g₁ x‖ ≤ 1) (hb₂ : ∀ x ∈ I.sites, ‖g₂ x‖ ≤ 1)
    (h₀ : ∀ χ, Phase I.n χ → ‖cavg I.sites (fun x => g₀ x * χ x)‖ ≤ θ₀)
    (h₃ : ∀ χ, Phase I.n χ → ‖cavg I.sites (fun x => g₃ x * χ x)‖ ≤ θ₃) :
    ‖cavg (quads I.sites) (fun t =>
        g₀ t.1 * g₁ t.2.1 * g₂ t.2.2 * g₃ (t.2.1 + t.2.2 - t.1))‖ ≤
      2^I.n * (θ₃ * θ₀) := by
  have hSpos : (0:ℝ) < I.sites.card := by exact_mod_cast I.card_pos
  have hNpos : (0:ℝ) < Fintype.card (Padded I) := by
    exact_mod_cast (Fintype.card_pos (α := Padded I))
  have hθ₀ : 0 ≤ θ₀ := (norm_nonneg _).trans (h₀ _ (Phase.one _))
  have hθ₃ : 0 ≤ θ₃ := (norm_nonneg _).trans (h₃ _ (Phase.one _))
  have hcount : (I.sites.card : ℝ)^3 ≤ 2^I.n * ((quads I.sites).card : ℝ) := by
    exact_mod_cast quads_count I
  have hQpos : (0:ℝ) < (quads I.sites).card :=
    (mul_pos_iff_of_pos_left (pow_pos (by norm_num : (0:ℝ) < 2) I.n)).mp
      ((pow_pos hSpos 3).trans_le hcount)
  have hsq := square_bound (pairing I) (lift I g₀) (lift I g₁) (lift I g₂) (lift I g₃)
    (coeff_lift_le I g₀ h₀) (coeff_lift_le I g₃ h₃)
  rw [square_lift] at hsq
  have hp1 := lift_power I g₁ hb₁
  have hp2 := lift_power I g₂ hb₂
  obtain ⟨s,hs⟩ : ∃ s : ℝ, s = (I.sites.card : ℝ) / (Fintype.card (Padded I) : ℝ) :=
    ⟨_,rfl⟩
  rw [← hs] at hsq hp1 hp2
  have hs0 : 0 ≤ s := by
    rw [hs]
    exact div_nonneg hSpos.le hNpos.le
  have hNs : (Fintype.card (Padded I) : ℝ) * s = I.sites.card := by
    rw [hs,mul_div_assoc',mul_div_cancel_left₀ _ hNpos.ne']
  have hbound : ‖∑ t ∈ quads I.sites,
      g₀ t.1 * g₁ t.2.1 * g₂ t.2.2 * g₃ (t.2.1 + t.2.2 - t.1)‖ ≤
        (I.sites.card : ℝ)^3 * (θ₃ * θ₀) := by
    refine hsq.trans ?_
    have hA : s * θ₃ * (s * θ₀) *
        ((Pairing.power (lift I g₁) + Pairing.power (lift I g₂))/2) ≤
          s * θ₃ * (s * θ₀) * s :=
      mul_le_mul_of_nonneg_left (by linarith only [hp1,hp2])
        (mul_nonneg (mul_nonneg hs0 hθ₃) (mul_nonneg hs0 hθ₀))
    refine (mul_le_mul_of_nonneg_left hA (pow_nonneg hNpos.le 3)).trans (le_of_eq ?_)
    rw [← hNs]
    ring
  unfold cavg
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hQpos,div_le_iff₀ hQpos]
  calc ‖∑ t ∈ quads I.sites, g₀ t.1 * g₁ t.2.1 * g₂ t.2.2 * g₃ (t.2.1 + t.2.2 - t.1)‖
      ≤ (I.sites.card : ℝ)^3 * (θ₃ * θ₀) := hbound
    _ ≤ (2^I.n * ((quads I.sites).card : ℝ)) * (θ₃ * θ₀) :=
        mul_le_mul_of_nonneg_right hcount (mul_nonneg hθ₃ hθ₀)
    _ = 2^I.n * (θ₃ * θ₀) * ((quads I.sites).card : ℝ) := by ring

end DX
end FourTerm
