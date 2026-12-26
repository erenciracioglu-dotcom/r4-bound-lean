module

public import FourTermBound.DVCXPart
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid MeasureTheory
namespace CX
variable {m n : ℕ} {C u : ℝ} {i : Fin m} {f g : Vec m → ℝ}

def angle (u : ℝ) (f : Vec m → ℝ) (x : Vec m) := arctan (f x / u)

lemma angle_smooth (hf : ContDiff ℝ 1 f) (u : ℝ) : ContDiff ℝ 1 (angle u f) :=
  Real.contDiff_arctan.comp (hf.div_const u)

lemma angle_bound (u : ℝ) (f : Vec m → ℝ) (x : Vec m) : |angle u f x| ≤ 2 := by
  unfold angle
  exact (abs_le.mpr ⟨(neg_pi_div_two_lt_arctan _).le,
    (arctan_lt_pi_div_two _).le⟩).trans (by linarith only [pi_lt_four])

lemma angle_part (hf : ContDiff ℝ 1 f) (hu : 0 < u) (i : Fin m) (x : Vec m) :
    partD i (angle u f) x = u / (u^2 + f x^2) * partD i f x := by
  have h := (part_zero (angle_smooth hf u) i x).unique
    ((part_zero hf i x).div_const u).arctan
  simp only [zero_smul,add_zero] at h
  rw [h,div_pow,show 1 + f x^2 / u^2 = (u^2+f x^2)/u^2 by
    rw [add_div,div_self (by positivity : u^2 ≠ 0)]]
  field_simp

theorem AlongControl.angle (hr : AlongControl f n) (hf : ContDiff ℝ 1 f)
    (hu : 0 < u) : AlongControl (CX.angle u f) n := by
  intro i x
  obtain ⟨p,hp,he⟩ := hr i x
  refine ⟨p,hp,fun t => ?_⟩
  dsimp only
  rw [angle_part hf hu,mul_eq_zero,or_iff_right (by positivity)]
  exact he t

end CX
end FourTerm
