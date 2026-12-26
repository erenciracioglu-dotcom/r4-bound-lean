module

public import FourTermBound.DVRowCost
public import FourTermBound.DVDELift

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DE
variable {I : Box} {m n d k q D Q t : ℕ} {a b c u v r R L : ℝ}
  {V W : Progressions I.n} {x y : Vec I.n}

open DK Signal.Selection
variable {S : Frame k} {j : Pt k} {B : ℝ} {y₀ : Vec k}

def Known (S : Frame k) (j : Pt k) := ∀ z, S.space.mem z → rowValue j z = 0

lemma inv_integer (S : Frame k) (p : Pt k) :
    inverse S ((denominator S:ℝ) • asReal p) = asReal (numerator S p) := by
  have hd : (S.M.det:ℝ) ≠ 0 := by exact_mod_cast S.det
  ext i
  simp only [inverse_at,denominator_val,Pi.smul_apply,smul_eq_mul,asReal,numerator,
    Int.cast_mul,Int.cast_sum]
  field_simp
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

lemma Known.reduce (hj : Known S j) (x : Vec k) (h : ∀ i, i ∉ S.free →
    ModSmall (denominator S) (exp r) (rowValue (S.M i) x)) :
    ∃ v : Vec k, Bounded v (exp r) ∧ ∃ z : Pt k,
      rowValue j x = rowValue j (inverse S v) + rowValue j (asReal z) := by
  have hp (i : Fin k) : ∃ u : ℝ, ∃ a : ℤ, |u| ≤ exp r ∧ (i ∉ S.free →
      rowValue (S.M i) x = u + denominator S*(a:ℝ)) := by
    by_cases hi : i ∈ S.free
    · exact ⟨0,0,by simpa using (exp_pos r).le,fun hh => (hh hi).elim⟩
    obtain ⟨_,⟨a,rfl⟩,ha⟩ := h i hi
    exact ⟨_,a,ha,fun _ => (sub_add_cancel _ _).symm⟩
  choose v a hv ha using hp
  let X := v+(denominator S:ℝ) • asReal a
  have he : S.space.mem (x - inverse S X) := by
    apply (S.mem _).mpr
    intro i hi
    rw [show rowValue (S.M i) (x - inverse S X) =
      rowValue (S.M i) x-rowValue (S.M i) (inverse S X) by
        simp only [rowValue,Pi.sub_apply,mul_sub,sum_sub_distrib]]
    rw [solves,ha i hi]
    exact sub_self _
  have h₁ := DJ.char_add j (x-inverse S X) (inverse S X)
  rw [sub_add_cancel,hj _ he,zero_add] at h₁
  unfold X at h₁
  rw [map_add,inv_integer,DJ.char_add] at h₁
  exact ⟨v,hv,numerator S a,h₁⟩

lemma Known.control (hj : Known S j) (x : Vec k)
    (hk : (k:ℝ) ≤ B) (hs : S.good B) (hu : smallRow j (exp B))
    (h : ∀ i, i ∉ S.free → ModSmall (denominator S) (exp r) (rowValue (S.M i) x)) :
    ModSmall 1 (exp (3*B+2*k*B+r)) (rowValue j x) := by
  obtain ⟨v,hv,z,hz⟩ := hj.reduce x h
  have ht : Whole 1 (asReal z) := fun _ => Times.int _
  refine ⟨_,ht.row j,?_⟩
  rw [hz,add_sub_cancel_right]
  apply (DH.row_cap hu (inv_bound hk hs hv) (exp_pos _).le).trans
  have he : (k:ℝ) ≤ exp B := by linarith only [hk,add_one_le_exp B]
  apply (mul_le_mul_of_nonneg_right he (by positivity)).trans
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith

end DE
end FourTerm
