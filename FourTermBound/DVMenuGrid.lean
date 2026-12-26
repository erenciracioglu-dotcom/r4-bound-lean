module

public import FourTermBound.DVMenuCost
public import FourTermBound.DVCubeAvg

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DN
variable {p d C : ℕ} {w t c δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

variable {n a l m : ℕ} {b : ℝ}

namespace Menu
variable {x r H y : ℝ} {M : ℕ}


open DQ
variable {q k : ℕ}

def snap (H : ℝ) (v : Vec d) : Pt d := fun i => ⌊(v i + exp H)*exp (20*H)⌋
def point (H : ℝ) (z : Pt d) : Vec d := fun i => (z i:ℝ)/exp (20*H) - exp H

lemma snap_mem (hh : 100 ≤ H) {v : Vec d} (hv : Bounded v (exp H)) :
    snap H v ∈ cube d (pieces H) := by
  rw [cube_mem]
  intro i
  obtain ⟨hl,hu⟩ := abs_le.mp (hv i)
  refine ⟨Int.floor_nonneg.mpr (mul_nonneg (by linarith only [hl]) (exp_pos _).le),?_⟩
  apply Int.floor_lt.mpr
  rw [Int.cast_natCast]
  have ht : v i + exp H ≤ exp H * exp H := by
    linarith only [hu,mul_le_mul_of_nonneg_left
      (show 2 ≤ exp H by linarith only [add_one_le_exp H,hh]) (exp_pos H).le]
  apply (mul_le_mul_of_nonneg_right ht (exp_pos _).le).trans_lt
  rw [← exp_add,← exp_add]
  exact (exp_lt_exp.mpr (show H+H+20*H < 100*H by linarith only [hh])).trans_le (Nat.le_ceil _)

lemma snap_error (H : ℝ) (v : Vec d) : Bounded (v - point H (snap H v)) (exp (-(20*H))) := by
  intro i
  simp only [Pi.sub_apply,point,snap,abs_le,exp_neg,← one_div]
  have hu := Int.floor_le ((v i+exp H)*exp (20*H))
  have hl := Int.lt_floor_add_one ((v i+exp H)*exp (20*H))
  generalize ⌊(v i+exp H)*exp (20*H)⌋ = z at hu hl ⊢
  constructor <;> field_simp <;> linarith only [hu,hl]

lemma period (hh : 100 ≤ H) (hq : (q:ℝ) ≤ exp H) : q^2 < pieces H := by
  have ht : (q:ℝ)^2 < (pieces H:ℝ) := by
    apply (pow_le_pow_left₀ (Nat.cast_nonneg _) hq 2).trans_lt
    rw [sq,← exp_add]
    exact (exp_lt_exp.mpr (show H+H < 100*H by linarith only [hh])).trans_le (Nat.le_ceil _)
  exact_mod_cast ht

lemma rems_in_grid (hq : 0 < q) (he : q^2 < pieces H) (z : Pt d) :
    rems (q^2) z ∈ cube d (pieces H) := by
  apply cube_mem.mpr
  intro i
  obtain ⟨hl,hu⟩ := cube_mem.mp (rems_mem (pow_pos hq 2) z) i
  exact ⟨hl,hu.trans (by exact_mod_cast he)⟩

end Menu
end DN
end FourTerm
