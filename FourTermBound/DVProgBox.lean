module

public import FourTermBound.DVProgArray
public import FourTermBound.DVMeshControl

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Matrix
namespace DG.Progression
open Mesh
variable {d n : ℕ} {I : Box} {b r s : ℝ}
  {V : Matrix (Fin d) (Fin I.n) ℤ} {M : Fin d → ℕ} {u v : Pt d}
  {p q : Pt (d+I.n)} {x y c : Pt I.n} {Y : Table (d+I.n)} {ω : Vec (d+I.n)}

def box (M : Fin d → ℕ) (r : ℝ) := Fintype.piFinset fun i =>
  Icc (-⌊r*M i⌋) ⌊r*M i⌋
def weight (I : Box) (M : Fin d → ℕ) : Vec (d+I.n) :=
  Fin.append (fun i => (M i:ℝ)) (fun _ => 1/10)

lemma mem : v ∈ box M r ↔ ∀ i, |(v i:ℝ)| ≤ r*M i := by
  simp only [box,Fintype.mem_piFinset,mem_Icc,abs_le]
  apply forall_congr'
  intro i
  rw [← neg_le_neg_iff (b:=-⌊r*M i⌋),neg_neg,Int.le_floor,Int.le_floor,Int.cast_neg]
  constructor <;> rintro ⟨h,g⟩ <;> constructor <;> linarith only [h,g]

lemma box_mono (h : s ≤ r) : box M s ⊆ box M r :=
  fun _ hv => mem.mpr fun i => (mem.mp hv i).trans (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))

lemma has_zero (M : Fin d → ℕ) (hr : 0 ≤ r) : (0 : Pt d) ∈ box M r := by
  apply mem.mpr
  intro i
  simp only [Pi.zero_apply,Int.cast_zero,abs_zero]
  positivity

lemma weight_pos (I : Box) (hm : ∀ i, 0 < M i) (j) : 0 < weight I M j := by
  cases j using Fin.addCases
  · rw [weight,Fin.append_left]
    exact_mod_cast hm _
  rw [weight,Fin.append_right]
  norm_num

lemma volume (I : Box) (M : Fin d → ℕ) :
    (∏ i, weight I M i) = (∏ i, (M i:ℝ))*(1/10:ℝ)^I.n := by
  rw [Fin.prod_univ_add]
  simp only [weight,Fin.append_left,Fin.append_right,prod_const,card_univ,Fintype.card_fin]

lemma horizontal (h : Scale (weight I M) (asReal p) r) : left d I.n p ∈ box M r := by
  apply mem.mpr
  intro i
  have ht := h (Fin.castAdd I.n i)
  rw [weight,Fin.append_left] at ht
  exact ht

lemma vertical (h : Scale (weight I M) (asReal p) r) (hr : r ≤ 8) :
    right d I.n p = 0 := by
  ext j
  have ht := h (Fin.natAdd d j)
  rw [weight,Fin.append_right,asReal] at ht
  have he : |(p (Fin.natAdd d j):ℝ)| < 1 := by linarith only [hr,ht]
  have hf : |p (Fin.natAdd d j)| < 1 := by exact_mod_cast he
  rw [right,Pi.zero_apply]
  rw [abs_lt] at hf
  omega

lemma scaled (h : left d I.n p ∈ box M r) (hv : right d I.n p = 0) (hr : 0 ≤ r) :
    Scale (weight I M) (asReal p) r := by
  intro j
  cases j using Fin.addCases with
  | left i =>
    rw [weight,Fin.append_left]
    exact mem.mp h i
  | right j =>
    have he : p (Fin.natAdd d j) = 0 := congrFun hv _
    rw [weight,Fin.append_right,asReal,he,Int.cast_zero,abs_zero]
    positivity

end DG.Progression
end FourTerm
