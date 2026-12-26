module

public import FourTermBound.DVProfile

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid

namespace Smoothing

variable {α β : Type} {a k : ℕ} {S : Vec a} {r η η₀ ε μ : ℝ} {q : ℕ}
    {A : Fin k → Vec a} {D : Sample α a k}

def before (active gate : Prop) (w c v η η₀ : ℝ) :=
  if active then (if gate then w * (c * v - η) else 0) - η₀ else 0

def after (active gate : Prop) (w c v μ : ℝ) :=
  if active then (if gate then w * (c * v) else 0) - μ else 0

lemma signed {b u v e : ℝ} (hb : |b| ≤ 1) (h : |u-v| ≤ e) :
    b*v-e ≤ b*u := by
  have h₁ := (mul_le_of_le_one_left (abs_nonneg _) hb).trans h
  rw [← abs_mul] at h₁
  linarith only [(abs_le.mp h₁).1]

lemma after_avg (s : Finset α) (h : s.Nonempty) (act gate : Prop)
    (v : α → ℝ) (w c μ : ℝ) :
    avg s (fun u => after act gate w c (v u) μ) = after act gate w c (avg s v) μ := by
  by_cases ha : act
  · by_cases hg : gate
    · simp only [after,ite_eq_left ha,ite_eq_left hg,avg.sub,avg.const h,avg.mul]
    · simp only [after,ite_eq_left ha,ite_eq_right hg,avg.const h]
  · simp only [after,ite_eq_right ha,avg.const h]

lemma after_lower (act gate : Prop) {w c v z M : ℝ}
    (hw : 0 ≤ w) (hc : |c| ≤ 1) (hh : |M*z-v| ≤ η) (hμ : M*μ ≤ η₀) :
    before act gate w c v η η₀ ≤ M * after act gate w c z μ := by
  by_cases ha : act
  · by_cases hg : gate
    · simp only [before,after,ite_eq_left ha,ite_eq_left hg]
      linarith only [mul_le_mul_of_nonneg_left (signed hc hh) hw,hμ]
    · simp only [before,after,ite_eq_left ha,ite_eq_right hg]
      linarith only [hμ]
  · simp [after,before,ha]

theorem choose_sample (hs : ∀ i, 0 < S i) (hr : 0 < r) (hq : 0 < q)
    (h : ShiftEstimate D (massFactor S) S r q A ε)
    (hε : ε ≤ η) (hμ : cost S r q * μ ≤ η₀)
    (s : Finset β) (active gate : β → Prop) (w c : β → ℝ) (z : β → Pt a) (Z : β → Vec k)
    (hw : ∀ x ∈ s, 0 ≤ w x) (hc : ∀ x ∈ s, |c x| ≤ 1)
    (score : 0 < ∑ x ∈ s, before (active x) (gate x) (w x) (c x)
      (profile D (massFactor S) (z x) (Z x)) η η₀) :
    ∃ u ∈ D.sites, 0 < ∑ x ∈ s, after (active x) (gate x) (w x) (c x)
      (summand D S r q A (z x) (Z x) u) μ := by
  apply avg.select _ D.present
  apply pos_of_mul_pos_right _ (cost_pos hs hr hq).le
  apply lt_of_lt_of_le score
  rw [← avg.commute_sum, mul_sum]
  apply sum_le_sum
  intro x hx
  rw [after_avg _ D.present]
  exact after_lower _ _ (hw x hx) (hc x hx) ((smooth hs hr hq h _ _).trans hε) hμ

lemma choose_key (s : Finset β) (active gate : β → Prop) (f : β → ℝ)
    {ι : Type} (key : β → ι) (hk : ∀ x y, key x = key y → (gate x ↔ gate y))
    (hμ : 0 ≤ μ)
    (h : 0 < ∑ x ∈ s, if active x then (if gate x then f x else 0) - μ else 0) :
    ∃ y ∈ s, gate y ∧
      0 < ∑ x ∈ s, if active x ∧ key x = key y then f x - μ else 0 := by
  obtain ⟨i,hi⟩ := positive_part h key
  obtain ⟨y,hy,hy'⟩ := sum_pos_select hi
  have he : key y = i := by
    by_contra hf
    simp [hf] at hy'
  have hg : gate y := by
    by_contra hf
    by_cases ha : active y
    · simp only [ite_eq_left he,ite_eq_left ha,ite_eq_right hf] at hy'
      linarith only [hy',hμ]
    · simp [he,ha] at hy'
  refine ⟨y,hy,hg,lt_of_lt_of_eq hi ?_⟩
  refine sum_congr rfl fun x _ => ?_
  rw [he]
  by_cases hxi : key x = i
  · have hxg := (hk x y (hxi.trans he.symm)).mpr hg
    simp [hxi,hxg]
  · simp [hxi]

end Smoothing
end FourTerm
