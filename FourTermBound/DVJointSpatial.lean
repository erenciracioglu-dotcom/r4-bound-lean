module

public import FourTermBound.DVJointShifts

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DM
open Grid Local Fourier
variable {I : Box} {d n q : ℕ} {U : Fiber I d} {b : ℝ}

open Smoothing
variable {W : Kernel d} {r : ℝ}



namespace Joint
variable {F : Pt I.n → Vec I.n → Vec d → ℝ}

open MeasureTheory CX
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω → Vec d} {G : Pt I.n → Vec I.n → ℝ}


variable {ε : ℝ}

lemma nearby (hq : 0 < q) (he : ∀ i, 2*(q:ℝ)/I.H i ≤ ε)
    (x : Vec I.n) {z : Pt I.n} (hz : z ∈ DQ.cube I.n q) (i : Fin I.n) :
    |normalized I (z+I.bin x) i-x i| ≤ ε := by
  have hh : 0 < (I.H i:ℝ) := by exact_mod_cast I.pos i
  have hk : (I.bin x i:ℝ) ≤ (I.H i:ℝ)*x i ∧ (I.H i:ℝ)*x i < (I.bin x i:ℝ)+1 :=
    Int.floor_eq_iff.mp rfl
  obtain ⟨ha,hb⟩ := DQ.cube_mem.mp hz i
  have h₁ : (0:ℝ) ≤ z i := by exact_mod_cast ha
  have h₂ : (z i:ℝ) < q := by exact_mod_cast hb
  have h₃ : (1:ℝ) ≤ q := by exact_mod_cast hq
  apply le_trans _ (he i)
  rw [normalized,Pi.add_apply,Int.cast_add,div_sub' hh.ne',abs_div,abs_of_pos hh]
  apply div_le_div_of_nonneg_right _ hh.le
  rw [abs_le]
  constructor <;> linarith only [hk,h₁,h₂,h₃]

def independentMean (q : ℕ) (G : Pt n → Vec n → ℝ) :=
  ∫ Y, avg (DQ.cube n q) (fun x => G x Y) ∂cubeLaw n

theorem spatial (hf : Joint W q b F) (hi : Integral W μ T F G)
    (hq : 0 < q) (he : ∀ i, 2*(q:ℝ)/I.H i ≤ ε) (hε : 0 ≤ ε) :
    |avg I.sites (fun i => G i (normalized I i)) - independentMean q G| ≤
      exp b * (I.n*ε + ε) := by
  let g (Y : Vec I.n) (x : Pt I.n) := (exp b)⁻¹ * G x Y
  have hc (Y x) : |g Y x| ≤ 1 := by
    unfold g
    rw [inv_mul_eq_div,abs_div,abs_of_pos (exp_pos _)]
    exact (div_le_one (exp_pos _)).mpr (hi.cap hf _ _)
  have hg (Y) : DQ.Cyclic q (g Y) := fun _ _ hx => congrArg (_ * ·) (hi.cyclic hf Y _ _ hx)
  have hn : Integrable (fun Y => avg (DQ.cube I.n q) (g Y)) (cubeLaw I.n) := by
    unfold avg
    apply Integrable.div_const
    apply integrable_finsetSum
    intro x _
    exact Integrable.of_bound (continuous_const.mul (hi.cont hf x)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun Y => by rw [Real.norm_eq_abs]; exact hc _ _)
  have hd (Y : Vec I.n) (_ : ∀ i, Y i ∈ Set.Ico (0:ℝ) 1)
      (z : Pt I.n) (hz : z ∈ DQ.cube I.n q) :
      |g (normalized I (z+I.bin Y)) (z+I.bin Y) - g Y (z+I.bin Y)| ≤ ε := by
    unfold g
    rw [← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr (exp_pos b)),inv_mul_le_iff₀ (exp_pos _)]
    exact hi.regular hf (Matches.same _ _) hε (nearby hq he Y hz)
  have ht := I.coupled hq he (fun x => g (normalized I x) x) (fun _ => hc _ _) g hg hn hd
  simp only [g,avg.mul,integral_const_mul,← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr (exp_pos b))] at ht
  exact (inv_mul_le_iff₀ (exp_pos _)).mp ht

end Joint
end DM
end FourTerm
