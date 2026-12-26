module

public import FourTermBound.DVDDIntLift

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing
namespace DD
variable {d k m n f q D N : ℕ} {b r L B : ℝ} {I J : Box} {u : Pt k}
  {x y : Vec d} {G : Law d 1} {T : Vec d → ℂ}

open DH DI.Sample
variable {X : Line J.n d} {Z : Pt J.n → ℝ} {φ : Vec d → ℂ}

namespace Binary
variable {s : ℝ} {t : Pt m} {p : Pt d}

lemma split_int (a : Pt (m+d)) : ∃ x : Pt m, ∃ p : Pt d, a = Fin.append x p := by
  refine ⟨fun i => a (Fin.castAdd d i),fun j => a (Fin.natAdd m j),?_⟩
  ext i
  cases i using Fin.addCases <;> simp

lemma discrete (J : Box) (X : Line J.n d) : ∃ r : ℝ, 0 < r ∧ Discrete (fits J X) r := by
  let R : ℝ := 1 + ∑ i, (J.H i:ℝ)
  have hr : 1 ≤ R := le_add_of_nonneg_right (by positivity)
  have hl : 0 < R := lt_of_lt_of_le zero_lt_one hr
  refine ⟨1/R,by positivity,?_⟩
  intro a s hs ha
  have he : s < 1 := hs.trans_le ((div_le_iff₀ hl).mpr (by simpa only [one_mul] using hr))
  have ht (i) : s*(J.H i:ℝ) < 1 := by
    have hi : 0 < (J.H i:ℝ) := by exact_mod_cast J.pos i
    apply (mul_lt_mul_of_pos_right hs hi).trans_le
    rw [one_div,← div_eq_inv_mul,div_le_one hl]
    have hu := single_le_sum (f:=fun i => (J.H i:ℝ))
      (fun _ _ => Nat.cast_nonneg _) (mem_univ i)
    exact hu.trans (le_add_of_nonneg_left zero_le_one)
  obtain ⟨x,p,rfl⟩ := split_int a
  obtain ⟨rfl,rfl⟩ := tiny ha he ht
  ext i
  cases i using Fin.addCases <;> simp

end Binary

end DD
end FourTerm
