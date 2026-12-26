module

public import FourTermBound.DVTilePhase

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DG.Tile
variable {n k d m : ℕ} {b r L s t : ℝ} {u v y z : Vec d}
  {x x' : Vec (d+d)} {p q : Pt d}

variable {W R : Vec d → ℝ} {P : Pulse}

variable {c : ℂ}
open scoped ComplexConjugate

def turn (c : ℂ) (x : ℝ) := (1 + (c * wave x).re)/2

lemma turn_cap (h : ‖c‖ ≤ 1) (x : ℝ) : 0 ≤ turn c x ∧ turn c x ≤ 1 := by
  have hh := Complex.abs_re_le_norm (c * wave x)
  rw [norm_mul,wave.norm,mul_one] at hh
  unfold turn
  constructor <;> linarith only [abs_le.mp hh,h]

lemma turn_lip (h : ‖c‖ ≤ 1) (x y : ℝ) : |turn c x-turn c y| ≤ 8*|x-y| := by
  have hh := Complex.abs_re_le_norm (c*wave x-c*wave y)
  rw [Complex.sub_re,← mul_sub,norm_mul] at hh
  have ht := hh.trans ((mul_le_of_le_one_left (norm_nonneg _) h).trans (wave.variation x y))
  rw [turn,turn,abs_le]
  constructor <;> linarith only [abs_le.mp ht,abs_nonneg (x-y)]

def pulse (h : ‖c‖ ≤ 1) : Pulse where
  read := turn c
  cap := turn_cap h
  period x i := by simp only [turn,wave.add,wave.integer,mul_one]
  lip := turn_lip h

lemma turn_diff (c : ℂ) (x : ℝ) : turn c x - turn (-c) x = (c*wave x).re := by
  simp only [turn,neg_mul,Complex.neg_re]
  ring

lemma optimal (z : ℂ) : ∃ c : ℂ, ‖c‖ ≤ 1 ∧ (c*z).re = ‖z‖ := by
  by_cases hz : z = 0
  · exact ⟨0,by simp,by simp [hz]⟩
  refine ⟨(‖z‖:ℂ)/z,?_,?_⟩
  · simp [hz]
  rw [div_mul_cancel₀ _ hz,Complex.ofReal_re]

end DG.Tile
end FourTerm
