module

public import FourTermBound.DVCubeCell
public import FourTermBound.DVAllShift
public import FourTermBound.DVCubeAvg

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid MeasureTheory Filter CX
namespace Box
variable (I : Box)

open DQ
variable {q : ℕ} {ε η : ℝ}

/-- A uniform increment below q makes the residue exactly uniform.
The only loss in its discrete marginal comes from the end faces. -/
theorem coupled (hq : 0 < q) (he : ∀ i, 2*(q:ℝ)/I.H i ≤ ε)
    (D : Pt I.n → ℝ) (hd : ∀ x, |D x| ≤ 1)
    (F : Vec I.n → Pt I.n → ℝ) (hc : ∀ x, Cyclic q (F x))
    (hi : Integrable (fun x => avg (cube I.n q) (F x)) (cubeLaw I.n))
    (h : ∀ x, (∀ i, x i ∈ Set.Ico (0:ℝ) 1) →
      ∀ r ∈ cube I.n q, |D (r+I.bin x) - F x (r+I.bin x)| ≤ η) :
    |avg I.sites D - ∫ x, avg (cube I.n q) (F x) ∂cubeLaw I.n| ≤ I.n*ε + η := by
  let g (k : Pt I.n) := avg (cube I.n q) fun r => D (r+k)
  apply (abs_sub_le _ (avg I.sites g) _).trans
  apply add_le_add
  · unfold g
    rw [abs_sub_comm,avg.commute,← avg.const (cube_nonempty I.n hq) (avg I.sites D),← avg.sub]
    apply avg.abs_le (cube_nonempty I.n hq)
    intro r hr
    simp_rw [add_comm r]
    apply I.real_shift D hd r (fun i => (cube_mem.mp hr i).1)
    intro i
    apply le_trans _ (he i)
    have hq' : (r i:ℝ) ≤ q := by exact_mod_cast (cube_mem.mp hr i).2.le
    gcongr
  apply I.cells hi
  intro x hx
  unfold g
  rw [← shift_avg hq (hc x) (I.bin x),← avg.sub]
  exact avg.abs_le (cube_nonempty I.n hq) (h x hx)

end Box
end FourTerm
