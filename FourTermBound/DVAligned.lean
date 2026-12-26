module

public import FourTermBound.DVModes

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DJ
open Grid Smoothing
variable {n a l d k C : ℕ} {b : ℝ} {R : Blocks n a l} {U : Progressions n}
  {F : Test d k} {g : Orbit n d k} {N : Vec a} {M : Fin a → ℕ}

variable {u : Pt k} {ν : Vec a} {q : ℕ} {A : Fin k → Vec a} {v : Pt a}

lemma row_action (A : Fin k → Vec a) (u : Pt k) (v : Pt a) :
    rowValue u (action A v) = rowValue v (transpose A u) := by
  simp only [rowValue,action,transpose,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma Aligned.phase (ha : Aligned N b q A u ν) (hq : 0 < q)
    (hN : ∀ i, 0 < N i) (hv : v ∈ boxShifts (squares N) (exp (-(b^151))) q) :
    ∃ z : ℤ, |rowValue u (action A v) - rowValue v ν - z| ≤
      a*(exp (-(b^151))*exp (b^149)) := by
  choose p hp using ha
  have h (i : Fin a) := mem_shifts.mp (Fintype.mem_piFinset.mp hv i)
  choose l hl using fun i => (h i).2
  refine ⟨∑ i, -(l i * p i),?_⟩
  rw [row_action,rowValue,rowValue,Int.cast_sum,← sum_sub_distrib,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  have h₁ (i : Fin a) :
      |(v i:ℝ)*transpose A u i - v i*ν i - ((-(l i*p i):ℤ):ℝ)| ≤
        exp (-(b^151))*exp (b^149) := by
    have he : (v i:ℝ)*transpose A u i - v i*ν i - ((-(l i*p i):ℤ):ℝ) =
        -(v i:ℝ)*(ν i - transpose A u i - p i/q) := by
      rw [hl i]
      push_cast
      field_simp
      ring
    rw [he,abs_mul,abs_neg]
    apply le_trans (mul_le_mul (h i).1 (hp i) (abs_nonneg _) (by unfold squares; positivity))
    unfold squares
    have hh := hN i
    exact le_of_eq (by field_simp)
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_sum (s:=univ) (fun i _ => h₁ i)

lemma row_add (z v : Pt a) (ν : Vec a) :
    rowValue (z+v) ν = rowValue z ν + rowValue v ν := by
  simp only [rowValue,Pi.add_apply,Int.cast_add,add_mul,sum_add_distrib]

lemma Aligned.change {m : Pt a} {T : Vec d → ℂ} (ha : Aligned N b q A u (freq M m))
    (hm : Mode F b u T) (hq : 0 < q) (hN : ∀ i, 0 < N i)
    (hv : v ∈ boxShifts (squares N) (exp (-(b^151))) q) (z : Pt a) (Z : Vec k) :
    ‖term R U g M u T (z+v) (Z+action A v) m - term R U g M u T z Z m‖ ≤
      8*(a*(exp (-(b^151))*exp (b^149))) := by
  obtain ⟨w,hw⟩ := ha.phase hq hN hv
  rw [term,term,← mul_sub,norm_mul]
  apply le_trans (mul_le_of_le_one_left (norm_nonneg _) (coeff_cap hm _))
  have he (r : ℝ) : wave r = wave (r+w) := by rw [wave.add,wave.integer,mul_one]
  rw [he (rowValue u Z - rowValue z (freq M m)),char_add,row_add]
  apply (wave.variation _ _).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 8)
  convert hw using 2
  ring

end DJ
end FourTerm
