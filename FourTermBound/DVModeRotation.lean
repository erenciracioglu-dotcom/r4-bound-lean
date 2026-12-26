module

public import FourTermBound.DVReadMode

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

open Fejer Fourier
variable {W : β → Test 0 k} {θ : β → Vec k} {u : Pt k}

def oriented (c : ℂ) (a : β → ℝ) (θ : β → Vec k) (u : Pt k) (i : β) :=
  (c * component a θ u i).re

lemma oriented_bound {c : ℂ} (hc : ‖c‖ = 1) (ha : ∀ i, |a i| ≤ 1)
    (θ : β → Vec k) (u : Pt k) (i : β) : |oriented c a θ u i| ≤ 1 := by
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul,hc,one_mul,component,norm_mul,wave.norm,mul_one,
    Complex.norm_real,Real.norm_eq_abs]
  exact ha i

lemma select_angle (hu : u ∈ important b s a W θ) :
    ∃ (z : Vec k) (c : ℂ), Bounded z 1 ∧ ‖c‖ = 1 ∧
      tiny b k/2 < avg s (fun i => oriented c a θ u i * (W i).F 0 z) := by
  obtain ⟨z,hz,hs⟩ := read_mode hu
  obtain ⟨c,hc,he⟩ := DP.rotate ((half_pos (show 0 < tiny b k from exp_pos _)).trans hs)
  refine ⟨z,c,hz,hc,?_⟩
  unfold oriented
  rw [DP.oriented_score s (fun i => (W i).F 0 z) c (component a θ u)]
  exact hs.trans_eq he.symm

lemma unrotate {c : ℂ} (hc : ‖c‖ = 1) (s : Finset β) (a : β → ℝ)
    (θ : β → Vec k) (u : Pt k) (h : β → ℝ) :
    avg s (fun i => oriented c a θ u i * h i) ≤
      ‖cavg s (fun i => ((a i*h i:ℝ):ℂ) * wave (rowValue u (θ i)))‖ := by
  unfold oriented
  rw [DP.oriented_score s h c (component a θ u)]
  apply (Complex.re_le_norm _).trans
  rw [norm_mul,hc,one_mul]
  apply le_of_eq
  congr 1
  apply cavg.congr
  intro i _
  rw [Complex.ofReal_mul,component,mul_right_comm]

end Signal
end FourTerm
