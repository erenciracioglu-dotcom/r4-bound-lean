module

public import FourTermBound.DVFiberMixed
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace FiberSum
open Matrix
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β]
  {A : Matrix α α ℤ} {B : Matrix α β ℤ} {z : α → ℤ} {x : β → ℤ}

variable {E : α → ℝ} {D : β → ℝ} {Y a δ : ℝ} {w : α → ℤ}
  {f : α → ℝ → ℝ} {g : β → ℝ → ℝ}

variable {M : Matrix α α ℝ} {N N' : Matrix α β ℝ} {y y' : α → ℝ} {t t' : β → ℝ}

open MeasureTheory
variable {F : (β → ℝ) → ℝ}

def cell (D : β → ℝ) (x : β → ℤ) :=
  Set.univ.pi (fun i => Set.Ico ((x i:ℝ)/D i) (((x i:ℝ)+1)/D i))

def code (D : β → ℝ) (t : β → ℝ) (i) := ⌊t i*D i⌋

omit [Fintype β] in
lemma in_cell (hd : ∀ i, 0 < D i) : t ∈ cell D x ↔ code D t=x := by
  rw [cell,Set.mem_univ_pi,funext_iff]
  refine forall_congr' fun i => ?_
  rw [Set.mem_Ico,div_le_iff₀ (hd i),lt_div_iff₀ (hd i),code,Int.floor_eq_iff]

omit [Fintype β] in
lemma cell_close (_hd : ∀ i, 0 < D i) (h : t ∈ cell D x) (i) :
    |scaled D x i-t i| ≤ (D i)⁻¹ := by
  obtain ⟨hl,hu⟩ := (Set.mem_univ_pi.mp h i)
  rw [abs_sub_comm,scaled,abs_of_nonneg (sub_nonneg.mpr hl),sub_le_iff_le_add]
  exact le_trans hu.le (by rw [add_div,one_div,add_comm])

lemma code_small (hd : ∀ i, 1 ≤ D i) (ht : ∀ i, |t i| ≤ 3) : code D t ∈ box D 5 := by
  rw [box_mem]
  intro i
  have hh := abs_le.mp (ht i)
  have hp : 0 ≤ D i := by linarith only [hd i]
  unfold code
  rw [abs_le]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hh.1 hp,Int.lt_floor_add_one (t i*D i),hd i]
  linarith only [mul_le_mul_of_nonneg_right hh.2 hp,Int.floor_le (t i*D i),hd i]

lemma cell_meas (D : β → ℝ) (x : β → ℤ) : MeasurableSet (cell D x) :=
  MeasurableSet.pi (Set.to_countable _) (fun _ _ => measurableSet_Ico)

lemma cell_size (hd : ∀ i, 0 < D i) (x : β → ℤ) :
    volume (cell D x) = ENNReal.ofReal (∏ i, D i)⁻¹ := by
  rw [cell,volume_pi,Measure.pi_pi,← prod_inv_distrib,ENNReal.ofReal_prod_of_nonneg
    (fun i _ => inv_nonneg.mpr (hd i).le)]
  apply prod_congr rfl
  intro i _
  rw [Real.volume_Ico,add_div,one_div,add_sub_cancel_left]

lemma cell_fin (hd : ∀ i, 0 < D i) (x : β → ℤ) : volume (cell D x) < ⊤ := by
  rw [cell_size hd]
  exact ENNReal.ofReal_lt_top

lemma cell_real (hd : ∀ i, 0 < D i) (x : β → ℤ) :
    volume.real (cell D x) = (∏ i, D i)⁻¹ := by
  rw [measureReal_def,cell_size hd,ENNReal.toReal_ofReal
    (inv_nonneg.mpr (prod_pos (fun i _ => hd i)).le)]

end FiberSum
end FourTerm
