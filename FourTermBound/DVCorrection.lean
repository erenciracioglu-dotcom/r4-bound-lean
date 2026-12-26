module

public import FourTermBound.DVWrap

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid

lemma quadratic_eval {n : ℕ} (Q : Quad n) : Quadratic (fun x => Q.eval x) :=
  ⟨Q,fun _ => rfl⟩

namespace Local
variable {n d k : ℕ} {s L : ℝ} {V : Window d k}

def corrected (V : Window d k) (b : Vec d) (z : Vec k) : Vec k :=
  fun j => z j + ∑ i, Int.fract (V.D j i) * b i

def lifted (V : Window d k) (b : Vec d) (z : Vec k) : Vec k :=
  fun j => z j + ∑ i, V.D j i * nearest (b i)

def liftedWeight (V : Window d k) (s : ℝ) (b : Vec d) (z : Vec k) : ℝ :=
  V.W (arg b s) * V.ψ (lifted V b z)

theorem twisting_corrected (h : Regular V L) (b : Vec d) (z : Vec k) :
    V.ψ (lifted V b z) = V.ψ (twisting V b (corrected V b z)) := by
  apply h.periodic
  intro j
  refine ⟨∑ i, ⌊V.D j i⌋ * nearest (b i),?_⟩
  rw [lifted,twisting,corrected,reduced,Int.cast_sum,sub_sub_eq_add_sub,add_assoc,add_sub_add_left_eq_sub,
    ← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [Int.cast_mul,Int.fract,residual]
  ring

theorem weight_corrected (h : Regular V L) (s : ℝ) (b : Vec d) (z : Vec k) :
    liftedWeight V s b z = weight V s b (corrected V b z) := by
  rw [liftedWeight,weight,twisting_corrected h]

theorem corrected_quad (V : Window d k) (A : Fin d → Quad n) (Z : Fin k → Quad n) :
    ∃ Q : Fin k → Quad n, ∀ x : Pt n,
      value Q x = corrected V (value A x) (value Z x) := by
  have h : ∀ j, Quadratic (fun x => corrected V (value A x) (value Z x) j) := by
    intro j
    apply (quadratic_eval (Z j)).add
    apply Quadratic.sum
    intro i
    exact (quadratic_eval (A i)).mul_left _
  exact ⟨fun j => (h j).choose,fun x => funext fun j => (h j).choose_spec x⟩

def left (z : Vec (d+k)) : Vec d := fun i => z (Fin.castAdd k i)
def right (z : Vec (d+k)) : Vec k := fun i => z (Fin.natAdd d i)

lemma left_value (A : Fin d → Quad n) (Z : Fin k → Quad n) (x : Pt n) :
    left (k:=k) (value (Fin.append A Z) x) = value A x := by
  ext i
  simp [left,value]

lemma right_value (A : Fin d → Quad n) (Z : Fin k → Quad n) (x : Pt n) :
    right (d:=d) (value (Fin.append A Z) x) = value Z x := by
  ext i
  simp [right,value]

end Local
end FourTerm
