module

public import FourTermBound.DVDMChart
public import FourTermBound.DVAmp
public import FourTermBound.DVDU

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DM
open Grid Local Fourier
variable {I : Box} {d n : ℕ} {U : Fiber I d} {b : ℝ}

def folded (x : Vec n) : Vec n := fun i => 4*|residual (x i)|

lemma folded_period {x y : Vec n} (h : ∀ i, ∃ j : ℤ, x i-y i = j) : folded x = folded y := by
  have hh := read_period (v:=1) 0 h
  simp only [read,sub_zero] at hh
  funext i
  have he := congrFun hh i
  simp only [arg,div_one] at he
  rw [folded,folded,he]

lemma fold_side (x y : ℝ) : |residual x| - |residual y| ≤ |x-y| := by
  apply sub_le_iff_le_add.mpr
  apply (Pack.residual_le x (nearest y)).trans
  simpa only [residual,sub_add_sub_cancel] using abs_add_le (x-y) (y-nearest y)

lemma folded_near {x y : Vec n} {r : ℝ} (h : ∀ i, |x i-y i| ≤ r) (i : Fin n) :
    |folded x i - folded y i| ≤ 4*r := by
  rw [folded,folded,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply abs_sub_le_iff.mpr
  exact ⟨(fold_side _ _).trans (h i),(fold_side _ _).trans ((abs_sub_comm _ _).trans_le (h i))⟩

def posn (I : Box) (i : Pt I.n) : Vec I.n := fun j => normalized I i j/4

lemma posn_affine (j : Fin I.n) : Affine fun i => posn I i j := by
  simpa only [posn,normalized,div_eq_mul_inv] using
    ((Affine.coord j).mul_right ((I.H j:ℝ)⁻¹)).mul_right ((4:ℝ)⁻¹)

lemma at_posn {i : Pt I.n} (hi : i ∈ I.sites) : folded (posn I i) = normalized I i := by
  funext j
  have hj : 0 < (I.H j:ℝ) := by exact_mod_cast I.pos j
  have h₀ : 0 ≤ (i j:ℝ) := by exact_mod_cast ((I.mem _).mp hi j).1
  have h₁ : (i j:ℝ) < I.H j := by exact_mod_cast ((I.mem _).mp hi j).2
  have hp : 0 ≤ posn I i j := by unfold posn normalized; positivity
  have hh : posn I i j < 1/2 := by
    unfold posn normalized
    linarith only [(div_lt_one hj).mpr h₁]
  have he : nearest (posn I i j) = 0 := nearest_eq (by simpa [abs_of_nonneg hp] using hh)
  rw [folded,residual,he,Int.cast_zero,sub_zero,abs_of_nonneg hp,posn]
  ring

end DM
end FourTerm
