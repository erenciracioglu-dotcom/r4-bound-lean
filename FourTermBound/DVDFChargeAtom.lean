module

public import FourTermBound.DVDFInsideCost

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
  [Fintype β] {a d : Ω → ℝ} {b : Ξ → ℝ} {B c C D : ℝ} {k : ℕ}

namespace Link
variable {P : Link Ω Ξ β α δ}

open Peel
variable {t : Finset β} {w : β → α} {y : β → δ} {j : ℕ} {l v : ℝ}

variable {s u : Finset β} {i : β}

def focus {Ω α : Type} [DecidableEq α] (μ : β → Measure α) (X : Ω → β → α)
    (t : Finset β) (w : β → α) (a : Ω → ℝ) (x : Ω) :=
  a x * cylinder μ X t w x

lemma Lists.focus_formula (h : Lists P) (hm : ∀ i, Full (P.μ i)) (hn : ∀ i, Full (P.ν i))
    (hw : ∀ i ∈ t, w i ∈ (P.μ i).atoms) (hy : ∀ i ∈ t, y i ∈ (P.ν i).atoms)
    (ht : t ⊆ P.s) (a : Ω → ℝ) (b : Ξ → ℝ) :
    P.pairing (focus P.μ P.X t w a) (focus P.ν P.Y t y b) =
      ∑ u ∈ t.powerset, P.inside u w y * (P.cut t w y).shifted a b u.card := by
  apply mul_left_cancel₀ (mul_pos (prob_pos hm hw) (prob_pos hn hy)).ne'
  rw [← pairing_scale,← h.atom_formula hm hn hw hy ht a b]
  exact congrArg₂ (P.pairing) (funext (part_eq hm hw a P.X)).symm
    (funext (part_eq hn hy b P.Y)).symm

lemma signed_cut {A D X Y z ε r : ℝ} (ha : |A-z*X| ≤ ε) (hd : |D-z*Y| ≤ ε)
    (he : 0 ≤ ε) (hr : 0 ≤ r ∧ r ≤ 4) :
    A-r*D ≤ z*(X-r*Y)+5*ε := by
  linarith only [(abs_le.mp ha).2,mul_le_mul_of_nonneg_left (abs_le.mp hd).1 hr.1,
    mul_le_mul_of_nonneg_right hr.2 he]

theorem Coupled.compare_cut (h : Coupled P) (hp : Precision P.μ P.m P.X B j)
    (hn : ∀ i, Full (P.ν i)) (ht : t ⊆ P.s) (hk : (t.card:ℝ) ≤ B^13)
    (hw : ∀ i ∈ t, w i ∈ (P.μ i).atoms) (hy : ∀ i ∈ t, y i ∈ (P.ν i).atoms)
    (hf : Frame (P.cut t w y) B k) (hr : B^16 ≤ P.r)
    (ha : admissible P.m a) (hd : admissible P.m d) (hb : admissible P.n b)
    (hc : Budget B c l) :
    P.compare (focus P.μ P.X t w a) (focus P.μ P.X t w d) (focus P.ν P.Y t y b) c l ≤
      P.density t w y * (P.cut t w y).compare a d b c l + 5*exp (-(B^16)/4) := by
  rw [compare,h.lists.focus_formula hp.full hn hw hy ht,
    h.lists.focus_formula hp.full hn hw hy ht]
  exact signed_cut (h.cost hp ht hk hw hy hf hr ha hb)
    (h.cost hp ht hk hw hy hf hr hd hb) (exp_pos _).le hc.range


end Link
end DF.Tensor
end FourTerm
