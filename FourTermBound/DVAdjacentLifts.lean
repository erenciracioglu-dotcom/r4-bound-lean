module

public import FourTermBound.DVTent
public import FourTermBound.DVGroup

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

def adjacent (x : ℝ) : Finset ℤ := {⌊x⌋,⌊x⌋+1}

lemma adjacent_sum (x : ℝ) : ∑ i ∈ adjacent x, tent 1 (x-i) = 1 := by
  have hh := Int.floor_le x
  have ht := Int.lt_floor_add_one x
  rw [adjacent,sum_pair (by omega),tent,tent,div_one,div_one,Int.cast_add,Int.cast_one,
    abs_of_nonneg (by linarith only [hh] : 0 ≤ x-⌊x⌋),
    abs_of_nonpos (by linarith only [ht] : x-(⌊x⌋+1:ℝ) ≤ 0)]
  rw [max_eq_right (by linarith only [ht]),max_eq_right (by linarith only [hh])]
  ring

lemma adjacent_mem {z : ℤ} {s : ℝ} (h : |s-z| < 1) : z ∈ adjacent s := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp h
  have he : (⌊s⌋:ℝ)-1 < z := by linarith only [Int.floor_le s,h₂]
  have ha : (z:ℝ) < ⌊s⌋+2 := by linarith only [Int.lt_floor_add_one s,h₁]
  have hh : ⌊s⌋-1 < z := by exact_mod_cast he
  have hb : z < ⌊s⌋+2 := by exact_mod_cast ha
  simp only [adjacent,mem_insert,mem_singleton]
  omega

def lifts (x : Vec d) := Fintype.piFinset fun i => adjacent (x i)

lemma lifts_card (x : Vec d) : (lifts x).card = 2^d := by
  have he (i : Fin d) : (adjacent (x i)).card = 2 := by
    rw [adjacent,card_pair (by omega)]
  simp [lifts,Fintype.card_piFinset,he]

lemma in_lifts {p : Pt d} (h : ∀ i, |x i - p i| < 1) : p ∈ lifts x :=
  Fintype.mem_piFinset.mpr fun i => adjacent_mem (h i)

lemma unity (x : Vec d) : ∑ p ∈ lifts x, shape 1 (x-asReal p) = 1 := by
  simp only [lifts,shape,Pi.sub_apply,asReal]
  rw [← prod_univ_sum (fun i => adjacent (x i)) (fun i (z : ℤ) => tent 1 (x i-z))]
  exact prod_eq_one fun i _ => adjacent_sum _

lemma open_support (h : shape 1 x ≠ 0) (i : Fin d) : |x i| < 1 := by
  by_contra! hn
  exact h (prod_eq_zero (mem_univ i) (tent_off zero_lt_one hn))

lemma weight_dist (hh : Bounded (x-y) r) :
    |shape 1 x - shape 1 y| ≤ d*r := by
  have ht (i : Fin d) : |tent 1 (x i) - tent 1 (y i)| ≤ r := by
    simpa only [div_one] using (tent_lip zero_lt_one (x i) (y i)).trans
      (div_le_div_of_nonneg_right (hh i) zero_le_one)
  simpa only [shape,card_univ,Fintype.card_fin] using
    prod_close univ _ _ (fun i => tent_range zero_lt_one (x i))
      (fun i => tent_range zero_lt_one (y i)) ht

end DD
end FourTerm
