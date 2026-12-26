module

public import FourTermBound.DVSeriesPeriod
public import FourTermBound.DVSeriesInvert

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Cubes
namespace Series
open DM Cubes.Count
variable {j n l m q L : ℕ} {a b h t N S R : ℝ}
variable {ν : Pos j → ℝ} {s t' : Finset (Col j)} {f g : Col j → ℂ}
variable {A D : ℝ} {M : ℕ}
variable {c : (Pos j → ℤ) → ℂ}

variable {α : Type} {u : Finset α} {r : α → ℂ} {Z : α → Pos j → ℤ} {z : Pos j → ℤ}

open Spectrum

/-- The same list and coefficients for every z in the prescribed box.
The inverse character has a minus sign in osc. -/
structure Estimate (j M : ℕ) (S a R : ℝ) (F : (Pos j → ℤ) → ℂ)
    (c : (Pos j → ℤ) → ℂ) : Prop where
  size : ((kept M c R).card:ℝ) ≤ exp (200*R)
  weight : ∑ x ∈ kept M c R, ‖coefficient M S c x‖ ≤ exp (10001*a^3)
  approx : ∀ x ∈ kept M c R, ∀ i, Approx S (exp (600*R)) (point M x i)
  cap : ∀ z : Pos j → ℤ, (∀ i, |(z i:ℝ)| ≤ exp (a^3)*S) → ‖F z‖ ≤ exp (10001*a^3)
  error : ∀ z : Pos j → ℤ, (∀ i, |(z i:ℝ)| ≤ exp (a^3)*S) →
    ‖F z - ∑ x ∈ kept M c R, coefficient M S c x * osc M x z‖ ≤ exp (-R)

theorem estimate (p : Spectrum j l M S a (transform u r Z M))
    (hs : Safe M S a) (hr : a^4 ≤ R) (hZ : ∀ i ∈ u, ∀ k, |(Z i k:ℝ)| ≤ 8*S) :
    Estimate j M S a R (value S u r Z) (transform u r Z M) := by
  let c := transform u r Z M
  have ht : kept M c R ⊆ mesh j M := filter_subset _ _
  have hc (v : Finset (Pos j → ℤ)) (z : Pos j → ℤ) :
      ‖∑ x ∈ v, coefficient M S c x * osc M x z‖ ≤ ∑ x ∈ v, ‖c x‖ := by
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro x _
    rw [norm_mul,osc,wave.norm,mul_one]
    exact coefficient_le p.scale hs.lo x
  refine ⟨p.kept_card hr,?_,fun _ h => p.kept_approx hr h,?_,?_⟩
  · exact ((sum_le_sum fun x _ => coefficient_le p.scale hs.lo x).trans
      (sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => norm_nonneg _))).trans p.mass
  · intro z hz
    rw [expand hs.pos (fun i hi => hs.no_wrap (hZ i hi) hz)]
    exact (hc _ _).trans p.mass
  intro z hz
  rw [expand hs.pos (fun i hi => hs.no_wrap (hZ i hi) hz),← sum_sdiff_eq_sub ht]
  exact (hc _ _).trans (p.tail hr)

end Series
end Cubes
end FourTerm
