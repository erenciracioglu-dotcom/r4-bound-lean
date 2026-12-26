module

public import FourTermBound.DVCollision

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Fourier
open Grid
variable {d M : ℕ}

def cube (d : ℕ) {M : ℕ} (hM : 0 < M) : Box := ⟨d,fun _ => M,fun _ => hM⟩

lemma present (hM : 0 < M) (d : ℕ) : (points M d).Nonempty := (cube d hM).present

lemma size (M d : ℕ) : (points M d).card = M^d := by
  simp [points,Fintype.card_piFinset,rangeInt,Int.card_Ico]

def character (u : Pt d) (z : Vec d) := wave (rowValue u z)

def mean (M : ℕ) (z : Vec d) := cavg (points M d) (fun u => character u z)

lemma mean_cap (hM : 0 < M) (z : Vec d) : ‖mean M z‖ ≤ 1 :=
  cavg.norm_le (present hM d) (fun _ _ => (wave.norm _).le)

lemma char_shift (u : Pt d) (z : Vec d) (i : Fin d) :
    character (u+axis i) z = wave (z i) * character u z := by
  rw [character,character,← wave.add]
  simp only [rowValue,Pi.add_apply,Int.cast_add,add_mul,sum_add_distrib]
  rw [add_comm]
  congr 1
  simp [axis,Pi.single_apply,ite_mul]

lemma mean_bound (hM : 0 < M) (z : Vec d) (i : Fin d) :
    ‖mean M z‖ * |residual (z i)| ≤ 1/(M:ℝ) :=
  geometric (I:=cube d hM) (f:=fun u => character u z)
    (fun _ => (wave.norm _).le) (fun u => char_shift u z i)

def total (u : Fin d → Pt d) : Pt d := fun j => ∑ i, u i j

lemma total_row (u : Fin d → Pt d) (z : Vec d) :
    rowValue (total u) z = ∑ i, rowValue (u i) z := by
  simp only [rowValue,total,Int.cast_sum,sum_mul]
  rw [sum_comm]

lemma total_mem {u : Fin d → Pt d} (hu : u ∈ copies (points M d) d) :
    total u ∈ points (d*M+1) d := by
  rw [points,Fintype.mem_piFinset]
  intro j
  have h (i : Fin d) : 0 ≤ u i j ∧ u i j < M :=
    mem_Ico.mp (Fintype.mem_piFinset.mp (copies_mem.mp hu i) j)
  apply mem_Ico.mpr
  refine ⟨sum_nonneg (fun i _ => (h i).1),?_⟩
  have hh := sum_le_sum (s:=univ) (fun i _ => (h i).2.le)
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at hh
  rw [Nat.cast_add,Nat.cast_one,Nat.cast_mul]
  exact lt_of_le_of_lt hh (lt_add_one _)

lemma diff_bound {u v : Fin d → Pt d} (hu : u ∈ copies (points M d) d)
    (hv : v ∈ copies (points M d) d) :
    smallRow (total u - total v) ((d*M+1:ℕ):ℝ) := by
  intro j
  have h₁ := mem_Ico.mp (Fintype.mem_piFinset.mp (total_mem hu) j)
  have h₂ := mem_Ico.mp (Fintype.mem_piFinset.mp (total_mem hv) j)
  rw [Pi.sub_apply]
  exact_mod_cast (show |total u j-total v j| ≤ ((d*M+1:ℕ):ℤ) by rw [abs_le]; omega)

lemma total_char (M : ℕ) (z : Vec d) :
    cavg (copies (points M d) d) (fun u => character (total u) z) = (mean M z)^d := by
  simp only [character,total_row,wave.sum]
  exact copy_power _ _ (fun i => wave (rowValue i z))

lemma energy (M : ℕ) (z : Vec d) :
    (‖mean M z‖ ^ d)^2 =
      avg (copies (points M d) d) (fun u => avg (copies (points M d) d)
        (fun v => (character (total u-total v) z).re)) := by
  rw [← norm_pow,← total_char,cavg.square]
  refine avg.congr fun u _ => avg.congr fun v _ => ?_
  have he : rowValue (total u - total v) z = rowValue (total u) z - rowValue (total v) z := by
    simp only [rowValue,Pi.sub_apply,Int.cast_sub,sub_mul,sum_sub_distrib]
  rw [character,character,character,he,wave.sub]

end Fourier
end FourTerm
