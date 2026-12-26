module

public import FourTermBound.DVFormsInt

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing
namespace CY
open DQ
variable {j s n a d k m p e q : ℕ} {D : System j s n a d k} {W : Inverse D}

variable {ι : Type} [Fintype ι]

lemma combine_eq (V : ι → Pt m) (c : ι → ℤ) :
    combine V c = ∑ i, c i • V i := by
  ext i
  simp [combine]

omit [Fintype ι] in
lemma polar_sum (F : Form m) (s : Finset ι) (V : ι → Pt m) (x : Pt m) :
    polar F (∑ i ∈ s, V i) x = ∑ i ∈ s, polar F (V i) x := by
  simp only [polar,pairing,Finset.sum_apply,sum_mul]
  rw [sum_comm]

omit [Fintype ι] in
lemma value_orthogonal_sum (F : Form m) (s : Finset ι) (V : ι → Pt m)
    (h : ∀ i j, i ≠ j → (q:ℤ) ∣ polar F (V i) (V j)) :
    (q:ℤ) ∣ value F (∑ i ∈ s, V i) - ∑ i ∈ s, value F (V i) := by
  induction s using Finset.induction_on with
  | empty => simp [value,pairing]
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi,value_add,polar_comm,polar_sum,add_right_comm,add_assoc,
      add_sub_add_left_eq_sub,add_sub_assoc]
    exact dvd_add (dvd_sum fun j hj => h _ _ (ne_of_mem_of_not_mem hj hi)) ih

theorem value_orthogonal (F : Form m) (V : ι → Pt m)
    (h : ∀ i j, i ≠ j → (q:ℤ) ∣ polar F (V i) (V j)) (c : ι → ℤ) :
    (q:ℤ) ∣ value F (combine V c) - ∑ i, c i ^ 2 * value F (V i) := by
  rw [combine_eq]
  have he (i j : ι) (hij : i ≠ j) : (q:ℤ) ∣ polar F (c i • V i) (c j • V j) := by
    rw [polar_smul,polar_comm,polar_smul]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (h _ _ hij.symm) _) _
  simpa only [value_smul] using value_orthogonal_sum F univ (fun i => c i • V i) he

lemma value_zero_span (F : Form m) (V : ι → Pt m)
    (hz : ∀ i, (q:ℤ) ∣ value F (V i))
    (h : ∀ i j, i ≠ j → (q:ℤ) ∣ polar F (V i) (V j)) (c : ι → ℤ) :
    (q:ℤ) ∣ value F (combine V c) := by
  have he := dvd_add (value_orthogonal F V h c)
    (dvd_sum (s:=univ) fun i _ => dvd_mul_of_dvd_right (hz i) (c i ^ 2))
  rwa [sub_add_cancel] at he

lemma polar_self (F : Form m) (x : Pt m) : polar F x x = 2 * value F x := by
  rw [polar_eq,value,two_mul]

end CY
end FourTerm
