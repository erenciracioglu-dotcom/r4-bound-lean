module

public import FourTermBound.DVLipBudget

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local MeasureTheory
attribute [local irreducible] B P T rank E
namespace DT
variable {p d m k C : ℕ} {w t δ : ℝ} {I : Box} {U : Fiber I d} {S : Setup p w U m k}
    {O : Outputs S} {M : Modular O} {f : Pt I.n → ℝ}

open CX


def smoothPrice (x V : ℝ) (a : ℕ) :=
  (radius x)⁻¹^a * (a * (1 / radius x) + exp x * (a * V))

lemma PriceBounds.change_bound {x V : ℝ} (h : PriceBounds x V) {a : ℕ} (ha : (a:ℝ) ≤ x) :
    smoothPrice x V a ≤ V^20 := by
  have h₀ : 1 ≤ V := by linarith only [h.size]
  have hp : 0 ≤ V := zero_le_one.trans h₀
  have hn := ha.trans h.data
  have hi : 0 < radius x := exp_pos _
  have h₁ : a * (1 / radius x) ≤ V^3 := by
    rw [one_div]
    apply (mul_le_mul hn h.inv (by positivity) hp).trans
    rw [← sq]
    exact pow_le_pow_right₀ h₀ (by decide)
  have h₂ : exp x * (a * V) ≤ V^3 := by
    apply (mul_le_mul h.vert (mul_le_mul_of_nonneg_right hn hp) (by positivity) hp).trans
    exact le_of_eq (by ring)
  have h₃ : V^3+V^3 ≤ V^4 := by
    rw [← two_mul,pow_succ' V 3]
    exact mul_le_mul_of_nonneg_right h.size (by positivity)
  unfold smoothPrice
  apply (mul_le_mul (h.tent a ha) ((add_le_add h₁ h₂).trans h₃) (by positivity) hp).trans
  rw [← pow_succ']
  exact pow_le_pow_right₀ h₀ (by decide)

lemma lip_integral {a : ℕ} {α : Type} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {G : Vec a → α → ℝ} {L : ℝ} (h : ∀ y, Integrable (G y) ν)
    (hl : ∀ z, Lip (fun y => G y z) L) : Lip (fun y => ∫ z, G y z ∂ν) L := by
  intro y y' r hr hh
  dsimp only
  rw [← integral_sub (h y) (h y'),← Real.norm_eq_abs]
  have hp : ∀ᵐ z ∂ν, ‖G y z-G y' z‖ ≤ L*r :=
    Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hl z y y' r hr hh
  simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const hp

end DT
end FourTerm
