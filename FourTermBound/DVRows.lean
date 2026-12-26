module

public import FourTermBound.DVSelect
public import FourTermBound.DVResidue

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace Smoothing

def rems {d : ℕ} (q : ℕ) (b : Pt d) : Pt d := fun i => b i % (q:ℤ)
def integers {d : ℕ} (b : Vec d) : Pt d := fun i => nearest (b i)
def linear {a d : ℕ} (H : Fin a → Pt d) (b : Pt d) : Pt a :=
  fun j => ∑ i, H j i * b i

variable {d a k q g m : ℕ} {x y z : Pt d}

theorem matches_iff (q : ℕ) (x y : Pt d) : Matches q x y ↔ rems q x = rems q y := by
  refine ⟨fun h => funext fun i => ?_,fun h i => ?_⟩
  · exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd (h i))
  · exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (congrFun h i))

lemma Matches.mod (h : Matches m x y) (hg : g ∣ m) : Matches g x y :=
  fun i => dvd_trans (by exact_mod_cast hg : (g:ℤ) ∣ m) (h i)

lemma Matches.linear (h : Matches m x y) (H : Fin a → Pt d) :
    Matches m (linear H x) (linear H y) := by
  intro j
  rw [Smoothing.linear,Smoothing.linear,← sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  rw [← mul_sub]
  exact dvd_mul_of_dvd_right (h i) _

theorem split_matches (g q : ℕ) (H : Fin a → Pt d) (b : Pt d) (z : Pt a)
    (h : rems (g*q) x = rems (g*q) y) :
    (Matches g x b ∧ Matches q z (linear H x)) ↔
    (Matches g y b ∧ Matches q z (linear H y)) := by
  have h₀ := (matches_iff _ _ _).mpr h
  have h₁ := h₀.mod (dvd_mul_right g q)
  have h₂ := (h₀.mod (dvd_mul_left q g)).linear H
  simp only [matches_iff] at h₁ h₂ ⊢
  rw [h₁,h₂]

lemma sheet_residue (b : Vec d) (v : ℝ) (m : ℕ) (t : Pt d) :
    Local.sheet b v m t ↔ Local.block b v ∧ rems m (integers b) = rems m t := by
  rw [← matches_iff, Local.sheet, Matches]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  simp only [integers,dvd_def,sub_eq_iff_eq_add,add_comm (t i)]

def matrix (D : Fin k → Vec d) (A : Fin k → Vec a) (H : Fin a → Pt d) : Fin k → Vec d :=
  fun j i => D j i - ∑ l, A j l * H l i

theorem mat_action (D : Fin k → Vec d) (A : Fin k → Vec a) (H : Fin a → Pt d) (b : Pt d) :
    action (matrix D A H) b = action D b - action A (linear H b) := by
  ext j
  simp only [action, matrix, Pi.sub_apply,linear,Int.cast_sum,Int.cast_mul, sub_mul, sum_sub_distrib]
  congr 1
  simp only [sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

theorem action_sub (A : Fin k → Vec a) (x y : Pt a) :
    action A (x-y) = action A x - action A y := by
  ext j
  simp only [action,Pi.sub_apply,Int.cast_sub,mul_sub,sum_sub_distrib]

theorem adjust_lift (D : Fin k → Vec d) (A : Fin k → Vec a) (H : Fin a → Pt d)
    (b : Pt d) (z : Vec k) (u : Pt a) :
    (z + action D b) + action A (u-linear H b) =
      (z + action (matrix D A H) b) + action A u := by
  rw [action_sub,mat_action]
  ext j
  simp only [Pi.add_apply,Pi.sub_apply]
  ring

end Smoothing
end FourTerm
