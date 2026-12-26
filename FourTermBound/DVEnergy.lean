module

public import FourTermBound.DVFrequencies

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Fourier
open Grid
variable {α : Type} {d M : ℕ} {s : Finset α} {Z : α → Vec d} {δ : ℝ}

theorem energy_lower (hs : s.Nonempty) (hM : 0 < M) (hδ : 0 ≤ δ)
    (h : ∀ b, smallRow b ((d*M+1:ℕ):ℝ) →
      -δ ≤ avg s (fun x => (character b (Z x)).re)) :
    1/((d*M+1:ℕ):ℝ)^d - δ ≤ avg s (fun x => (‖mean M (Z x)‖ ^ d)^2) := by
  let t := copies (points M d) d
  have ht : t.Nonempty := copies_pos (present hM d) _
  have he := collision ht (present (Nat.succ_pos (d*M)) d) total (fun _ hu => total_mem hu)
  rw [size,Nat.cast_pow] at he
  have h₁ (u v : Fin d → Pt d) (hu : u ∈ t) (hv : v ∈ t) :
      hit (total u) (total v)-δ ≤ avg s (fun x => (character (total u-total v) (Z x)).re) := by
    by_cases he' : total u = total v
    · have h₀ (x : α) : (character (total u-total v) (Z x)).re = 1 := by
        simp [he',character,rowValue]
      simp only [hit,ite_eq_left he',h₀,avg.const hs]
      exact sub_le_self _ hδ
    · rw [hit,ite_eq_right he',zero_sub]
      exact h _ (diff_bound hu hv)
  simp_rw [energy]
  rw [avg.swap]
  apply le_trans (sub_le_sub he le_rfl)
  have h₂ : ∀ (g : (Fin d → Pt d) → ℝ),
      avg t g - δ = avg t (fun i => g i - δ) := fun g => by rw [avg.sub,avg.const ht]
  rw [h₂]
  refine avg.mono fun u hu => ?_
  rw [h₂]
  exact avg.mono fun v hv => h₁ u v hu hv

def closeZero (z : Vec d) (r : ℝ) := ∀ i, ∃ j : ℤ, |z i-j| ≤ r

def testZero (z : Vec d) (r : ℝ) : ℝ := if closeZero z r then 1 else 0

theorem energy_upper (hs : s.Nonempty) (hM : 0 < M) {r t : ℝ} (hr : 0 < r) (ht : 1/(M:ℝ) ≤ t*r)
    (Z : α → Vec d) :
    avg s (fun x => (‖mean M (Z x)‖ ^ d)^2) ≤
      avg s (fun x => testZero (Z x) r) + (t^d)^2 := by
  rw [← avg.const hs ((t^d)^2),← avg.add]
  apply avg.mono
  intro x _
  by_cases h : closeZero (Z x) r
  · rw [testZero,ite_eq_left h]
    exact le_add_of_le_of_nonneg
      (pow_le_one₀ (by positivity) (pow_le_one₀ (by positivity) (mean_cap hM _)))
      (sq_nonneg _)
  · rw [testZero,ite_eq_right h,zero_add]
    unfold closeZero at h
    push Not at h
    obtain ⟨i,hi⟩ := h
    have he : ‖mean M (Z x)‖ ≤ t := by
      apply le_of_mul_le_mul_right _ hr
      exact (mul_le_mul_of_nonneg_left (hi (nearest _)).le (norm_nonneg _)).trans
        ((mean_bound hM (Z x) i).trans ht)
    exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) he d) 2

end Fourier
end FourTerm
