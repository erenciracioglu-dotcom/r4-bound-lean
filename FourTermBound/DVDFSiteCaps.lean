module

public import FourTermBound.DVDFPinPiece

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

/-- A bound on the actual mean on every further cylinder. Multiplying
back by its actual mass avoids any convention for empty restrictions. -/
def Limit (μ : β → Measure α) (ν : Measure Ω) (X : Ω → β → α) (a : Ω → ℝ)
    (s : Finset β) (B C : ℝ) :=
  ∀ t ⊆ s, t.card ≤ 2*⌈100*B⌉₊ → ∀ w, (∀ i ∈ t, w i ∈ (μ i).atoms) →
    amount μ ν X a t w ≤ C*amount μ ν X (fun _ => 1) t w

lemma Limit.bound (h : Limit μ ν X a s B C) (hp : Precision μ ν X B (j+1))
    (hc : 0 ≤ C) (ht : t ⊆ s) (hk : t.card ≤ 2*⌈100*B⌉₊) (w : β → α) :
    amount μ ν X a t w ≤ 2*C := by
  by_cases hw : ∀ i ∈ t, w i ∈ (μ i).atoms
  · rw [mul_comm]
    exact (h _ ht hk _ hw).trans (mul_le_mul_of_nonneg_left
      ((hp.capped s).cap (fun _ _ => le_rfl) ht hk w) hc)
  simp only [exact_amount,mass,invalid hw,mul_zero,sum_const_zero]
  positivity

lemma Limit.small (h : Limit μ ν X a s B C) (hp : Precision μ ν X B (j+1))
    (hc : 0 < C) (ha : admissible ν a) (ht : t ⊆ s) (hk : t.card ≤ ⌈100*B⌉₊)
    (w : β → α) :
    Small (pin μ t w) (restricted ν μ X t w) X (fun x => a x/(2*C)) (s \ t) ⌈100*B⌉₊ := by
  apply pin_small
  intro u hu hh y
  have he := h.bound hp hc.le (union_subset ht (hu.trans sdiff_subset))
    ((card_union_le t u).trans (show t.card+u.card ≤ 2*⌈100*B⌉₊ by omega)) (both t w y)
  rw [combined hu] at he
  have hl : amount μ (restricted ν μ X t w) X (fun x => a x/(2*C)) u y ≤ 1 := by
    rw [divide]
    exact (div_le_one (by positivity)).mpr he
  rw [exact_amount] at hl
  apply le_trans _ (hl.trans (one_le_pow₀ (by norm_num)))
  apply mass_le
  intro x hx
  rw [abs_of_nonneg (div_nonneg (ha x hx).1 (by positivity))]

lemma Limit.diffuse (h : Limit μ ν X a s B C) (hp : Precision μ ν X B (j+1))
    (hc : exp (-(100*B)) ≤ C) (ha : admissible ν a) (ht : t ⊆ s) (hk : t.card ≤ ⌈100*B⌉₊)
    (hw : ∀ i ∈ t, w i ∈ (μ i).atoms) :
    Diffuse (pin μ t w) (restricted ν μ X t w) X (fun x => a x/(2*C)) (s \ t) B := by
  have hh := hp.fix ((Nat.cast_le.mpr (show t.card ≤ 2*⌈100*B⌉₊ from by omega)).trans
    (count_pins hp.large)) hw
  have hl := (exp_pos _).trans_le hc
  refine ⟨hh.accuracy,hh.more,?_,h.small hp hl ha ht hk w⟩
  intro x hx
  refine ⟨div_nonneg (ha x hx).1 (by positivity),(div_le_iff₀ (by positivity)).mpr
    ((ha x hx).2.trans ?_)⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left (hc.trans (show C ≤ 2*C by
    linarith only [hl])) (exp_pos _).le)
  rw [← exp_add,add_neg_cancel,exp_zero]


end Peel
end DF.Tensor
end FourTerm
