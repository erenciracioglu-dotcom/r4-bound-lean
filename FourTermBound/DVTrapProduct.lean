module

public import FourTermBound.DVTrapLaw

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace FiberSum
namespace LinearMesh
open Cubes.Hat MeasureTheory Smoothing
variable {D a x y K : ℝ} {p : ℤ → ℝ} {s : Finset ℤ}

variable {t : Finset ℤ} {u v : ℤ}

namespace Trap

variable {ι κ : Type} [Fintype ι] [DecidableEq ι]
  {S T : ι → Finset ℤ} {d : ι → ℝ}

lemma pi_avg (s : ι → Finset κ) (f : ι → κ → ℝ) :
    avg (Fintype.piFinset s) (fun x => ∏ i, f i (x i)) =
      ∏ i, avg (s i) (f i) := by
  simp only [avg,Fintype.card_piFinset,Nat.cast_prod,prod_div_distrib,prod_univ_sum]

lemma pi_pair (S T : ι → Finset κ) (f : ι → κ → κ → ℝ) :
    avg (Fintype.piFinset S) (fun x => avg (Fintype.piFinset T)
      (fun y => ∏ i, f i (x i) (y i))) =
      ∏ i, avg (S i) (fun a => avg (T i) (f i a)) := by
  have he (x : ι → κ) := pi_avg T (fun i => f i (x i))
  simp only [he]
  exact pi_avg S (fun i x => avg (T i) (f i x))

omit [DecidableEq ι] in
lemma mask {α : Type} [DecidableEq α] (x z : ι → α) :
    (if x=z then (1:ℝ) else 0) = ∏ i, (if x i=z i then (1:ℝ) else 0) := by
  by_cases h : x=z
  · simp [h]
  rw [ite_eq_right h]
  rw [funext_iff,not_forall] at h
  obtain ⟨i,hi⟩ := h
  exact (prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm

lemma atom (s t : Finset ℤ) (z : ℤ) :
    avg s (fun i => avg t (fun j => if i+j=z then (1:ℝ) else 0)) = law s t z := by
  have hi (i : ℤ) :
      ∑ j ∈ t, (if i+j=z then (1:ℝ) else 0) = if z-i ∈ t then 1 else 0 := by
    simp only [show ∀ j, i+j=z ↔ j=z-i from fun _ => by omega]
    simp
  simp only [avg,hi,div_eq_mul_inv,← sum_mul,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  unfold law overlap
  simp only [div_eq_mul_inv,mul_inv_rev,mul_assoc]

lemma atom_prod (S T : ι → Finset ℤ) (z : ι → ℤ) :
    avg (Fintype.piFinset S) (fun x => avg (Fintype.piFinset T)
      (fun y => if x+y=z then (1:ℝ) else 0)) = ∏ i, law (S i) (T i) (z i) := by
  simp only [mask,Pi.add_apply]
  apply (pi_pair S T (fun i x y => if x+y=z i then (1:ℝ) else 0)).trans
  exact prod_congr rfl fun i _ => atom _ _ _

lemma integrate {α γ : Type} [DecidableEq γ] (s : Finset α) (f : α → γ) (t : Finset γ)
    (h : ∀ x ∈ s, f x ∈ t) (F : γ → ℝ) :
    avg s (fun x => F (f x)) = ∑ z ∈ t, avg s (fun x => if f x=z then 1 else 0) * F z := by
  simp only [← avg.mul_right]
  rw [avg.commute_sum t s (fun z x => (if f x=z then 1 else 0) * F z)]
  apply avg.congr
  intro x hx
  simp [h x hx]

theorem vector_avg (hd : ∀ i, 1 ≤ d i)
    (h : ∀ i, ∀ x ∈ S i, ∀ y ∈ T i, |((x+y:ℤ):ℝ)| ≤ 2*d i)
    (F : (ι → ℤ) → ℝ) :
    avg (Fintype.piFinset S) (fun x => avg (Fintype.piFinset T) (fun y => F (x+y))) =
      ∑ z ∈ box d 3, (∏ i, law (S i) (T i) (z i)) * F z := by
  have he (x) (hx : x ∈ Fintype.piFinset S) (y) (hy : y ∈ Fintype.piFinset T) :
      x+y ∈ box d 3 :=
    box_mem.mpr fun i => (h i _ (Fintype.mem_piFinset.mp hx i)
      _ (Fintype.mem_piFinset.mp hy i)).trans (by linarith only [hd i])
  apply (avg.congr (fun x hx => integrate _ (fun y => x+y) (box d 3) (he x hx) F)).trans
  rw [← avg.commute_sum (box d 3) (Fintype.piFinset S) (fun z x =>
    avg (Fintype.piFinset T) (fun y => if x+y=z then (1:ℝ) else 0)*F z)]
  apply sum_congr rfl
  intro z _
  rw [avg.mul_right,atom_prod]

end Trap
end LinearMesh
end FiberSum
end FourTerm
