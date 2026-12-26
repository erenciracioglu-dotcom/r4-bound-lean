module

public import FourTermBound.DVShiftScore

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Signal
open Grid DJ Shifts
variable {n k d : ℕ} {β : Type} {s : Finset β} {F : Test d k}
  {a : β → ℝ} {X : β → Vec d} {Z : β → Vec k} {z : Vec k}
  {b r ε δ η : ℝ}

variable {ι α : Type} {u : Finset ι}
  {G : β → α → ℝ} {χ : ι → α → ℂ} {T : ι → β → ℂ}

def represents (s : Finset β) (u : Finset ι) (G : β → α → ℝ)
    (T : ι → β → ℂ) (χ : ι → α → ℂ) (ε : ℝ) :=
  ∀ i ∈ s, ∀ x, ‖(G i x:ℂ) - ∑ j ∈ u, T j i * χ j x‖ ≤ ε

def visible (s : Finset β) (u : Finset ι) (T : ι → β → ℂ) (δ : ℝ) :=
  u.filter fun j => δ ≤ ‖cavg s (T j)‖

lemma represents.sum (hs : s.Nonempty) (h : represents s u G T χ ε) (x : α) :
    ‖((avg s fun i => G i x):ℂ) - ∑ j ∈ u, cavg s (T j) * χ j x‖ ≤ ε := by
  have ht := cavg.dist hs (f:=fun i => (G i x:ℂ))
    (g:=fun i => ∑ j ∈ u, T j i * χ j x) (fun i hi => h i hi x)
  rw [cavg.cast,swap_sum (T:=fun j i => T j i * χ j x)] at ht
  simpa only [cavg.mul_right] using ht

variable [AddCommGroup α]

theorem constant (hs : s.Nonempty) (h : represents s u G T χ ε)
    (hδ : 0 ≤ δ) (h0 : ∀ j, χ j 0 = 1)
    (hc : ∀ j x, ‖χ j x‖ ≤ 1) (hv : ∀ j ∈ visible s u T δ, ∀ x, χ j x = 1)
    (x : α) :
    (avg s fun i => G i 0) - (2*ε + u.card*(2*δ)) ≤ avg s fun i => G i x := by
  have hh := h.sum hs 0
  simp only [h0,mul_one] at hh
  exact retains (h.sum hs x) hh (bound _ (fun j => χ j x) (fun j _ => hc j x)
    hδ (fun j hj h' => hv j (mem_filter.mpr ⟨hj,h'⟩) x))

theorem change (hs : s.Nonempty) (h : represents s u G T χ ε)
    (hδ : 0 ≤ δ) (h0 : ∀ j, χ j 0 = 1)
    (hc : ∀ j x, ‖χ j x‖ ≤ 1) (hv : ∀ j ∈ visible s u T δ, ∀ x, χ j x = 1)
    (hg : ∀ i ∈ s, ∀ x, |G i x| ≤ 1)
    (ht : r < (avg s fun i => G i 0) - (2*ε + u.card*(2*δ))) (w : β → α) :
    ∃ x, r < avg s fun i => G i (x + w i) :=
  Shifts.swap hs hg w (constant hs h hδ h0 hc hv) ht

end Signal
end FourTerm
