module

public import FourTermBound.DVClipLoss

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DP
variable {α : Type} {s : Finset α} {M θ : ℝ} {f a : α → ℝ}

variable {Good Atom : (α → ℝ) → Prop}

/-- Correlation needed to continue the iteration, with the phase
of the correlation incorporated in the real atom. -/
def Detects (s : Finset α) (M θ : ℝ) (Atom Good : (α → ℝ) → Prop) : Prop :=
  ∀ H, (∀ x ∈ s, |H x| ≤ M) → ¬Good H →
  ∃ a : α → ℝ, Atom a ∧ (∀ x ∈ s, |a x| ≤ 1) ∧ θ ≤ avg s (fun x => a x*H x)

def risk (s : Finset α) (M : ℝ) (f : α → ℝ) := avg s fun x => loss M (f x)

lemma step (hs : s.Nonempty) (hm : 0 ≤ M) (ht : 0 ≤ θ)
    (ha : ∀ x ∈ s, |a x| ≤ 1)
    (h : θ ≤ avg s (fun x => a x * clip M (f x))) :
    risk s M (fun x => f x - θ * a x) ≤ risk s M f - θ^2 := by
  have he : ∀ x ∈ s, loss M (f x - θ*a x) ≤
      loss M (f x) - 2*θ*(a x*clip M (f x)) + θ^2 := by
    intro x hx
    apply (decrease hm _ _).trans
    have hb : (θ*a x)^2 ≤ θ^2 := by
      rw [← sq_abs (θ*a x),abs_mul,abs_of_nonneg ht]
      exact pow_le_pow_left₀ (by positivity)
        ((mul_le_mul_of_nonneg_left (ha x hx) ht).trans_eq (mul_one _)) 2
    linarith only [hb]
  unfold risk
  apply (avg.mono he).trans
  rw [avg.add,avg.sub,avg.mul,avg.const hs]
  linarith only [mul_le_mul_of_nonneg_left h ht]

lemma risk_bound (hs : s.Nonempty) (hf : ∀ x ∈ s, |f x| ≤ 1) : risk s M f ≤ 1 := by
  apply avg.bound hs
  intro x hx
  apply (loss_le _ _).trans
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) (hf x hx) 2).trans_eq (one_pow _)

lemma tail (hm : 0 < M) (hf : risk s M f ≤ 1) :
    avg s (fun x => |f x - clip M (f x)|) ≤ 1/(2*M) := by
  rw [le_div_iff₀' (by positivity),← avg.mul]
  exact (avg.mono (fun _ _ => loss_lower hm.le _)).trans hf

end DP
end FourTerm
