module

public import FourTermBound.DVDFGram
public import FourTermBound.DVBoundary

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open scoped ComplexConjugate
namespace DF.Fourier
variable {α β : Type} {s : Finset α} {Γ : Finset (α → ℂ)} {F G χ ψ : α → ℂ}
  {a b δ r L : ℝ}


open Smoothing
variable {I : Box} {ε : ℝ} {y : Pt I.n}

lemma trim (h : 0 ≤ ε) (h' : ε ≤ 1/10) (hy : ∀ i, |(y i:ℝ)| ≤ ε*I.H i)
    (f : Pt I.n → ℂ) (hu : ∀ x, ‖f x‖ = 1) :
    ‖(∑ x ∈ I.sites, f x) - (∑ x ∈ I.interior ε, f (x+y))‖ ≤ 2*ε*I.n*I.sites.card := by
  have hi : Function.Injective (fun x : Pt I.n => x+y) := fun _ _ => add_right_cancel
  let T := (I.interior ε).image (fun x => x+y)
  have hs : T ⊆ I.sites := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact Box.translated hx hy
  have he : (∑ x ∈ T, f x) = ∑ x ∈ I.interior ε, f (x+y) := sum_image hi.injOn
  rw [← he,← sum_sdiff hs,add_sub_cancel_right]
  apply (norm_sum_le _ _).trans
  simpa only [hu,sum_const,nsmul_eq_mul,mul_one,T] using Box.omitted h h' hy

lemma zero_shifts (h : 0 ≤ ε) (h' : ε ≤ 1/10)
    (t : Finset (Pt I.n)) (ht : t.Nonempty)
    (hy : ∀ y ∈ t, ∀ i, |(y i:ℝ)| ≤ ε*I.H i)
    (f : Pt I.n → ℂ) (hu : ∀ x, ‖f x‖ = 1)
    (hz : ∀ x, cavg t (fun y => f (x+y)) = 0) :
    ‖cavg I.sites f‖ ≤ 2*ε*I.n := by
  have he := cavg.norm_le ht (fun y hy' => trim h h' (hy y hy') f hu)
  rw [cavg.sub,cavg.const ht,sum_mean] at he
  simp only [hz,sum_const_zero,sub_zero] at he
  rw [cavg,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) I.sites.card),
    div_le_iff₀ (show (0:ℝ) < I.sites.card by exact_mod_cast I.card_pos)]
  exact he

end DF.Fourier
end FourTerm
