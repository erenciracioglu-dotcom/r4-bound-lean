module

public import FourTermBound.DVDRTail
public import FourTermBound.DVDRMoment

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Local MeasureTheory Filter CX
namespace DR
variable {a m : ℕ} {i : Fin a} {x y r d L : ℝ}

open DT

variable {l : ℕ} {κ : ℝ} {V : Vec m → View a m}

namespace Selection
variable (H : Selection V l κ)

include H in
lemma tail (hk : 0 < κ) (hu : κ ≤ 1) (hl : a+3 ≤ l) (n : ℕ) :
    (cubeLaw m).real {x | 2/κ*2^n ≤ factor V x} ≤
       (a:ℝ)*l*((1/2)^n)^(a+1+1) := by
  have hh : 1 < (2:ℝ)/κ*2^n :=
    one_lt_mul_of_lt_of_le ((lt_div_iff₀ hk).mpr (by linarith only [hu]))
      (one_le_pow₀ (by norm_num))
  apply le_trans _ ((mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by positivity : (0:ℝ) ≤ (1/2)^n)
      (pow_le_one₀ (by norm_num) (by norm_num)) (by omega : a+1+1 ≤ l-1))
      (by positivity : (0:ℝ) ≤ a*l)))
  have he : 2*((2/κ*2^n)⁻¹/κ) = (1/2)^n := by rw [div_pow,one_pow]; field_simp
  rw [← he]
  exact (measureReal_mono (fun _ hx => large_factor hh hx)).trans
    (H.second_small hk (by positivity))

include H in
lemma estimate (hk : 0 < κ) (hu : κ ≤ 1) (hl : a+3 ≤ l) :
    Integrable (fun x => factor V x^(a+1)) (cubeLaw m) ∧
    (∫ x, factor V x^(a+1) ∂cubeLaw m) ≤ (2/κ)^(a+1)+(2/κ*2)^(a+1)*(a*l)*2 :=
  moment H.factor_meas (fun x => zero_le_one.trans (factor_one V x))
    (by positivity) (by positivity) (H.tail hk hu hl)

end Selection
end DR
end FourTerm
