module

public import FourTermBound.DVXOverlap

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open scoped ComplexConjugate
open Grid Matrix
namespace DX
open DG DC
variable {J : Box} {b : ℝ} {d : ℕ}

/-- The step map of a progression of the cyclic group. -/
def step (J : Box) (V : Matrix (Fin d) (Fin J.n) ℤ) : Pt d →+ Residue J where
  toFun v := project J (vecMul v V)
  map_zero' := by rw [zero_vecMul,map_zero]
  map_add' v w := by rw [add_vecMul,map_add]

/-- The angle of a character along the rows of a progression. -/
def rowAngle (J : Box) (V : Matrix (Fin d) (Fin J.n) ℤ) (ζ : Residue J) (j : Fin d) : ℝ :=
  ∑ i, ((ζ i).val:ℝ) * (V j i:ℝ) / J.H i

/-- The linear part of the difference of a quadratic polynomial along the
step `l`. -/
def bend (Q : _root_.FourTerm.Quad d) (l : Pt d) (i : Fin d) : ℝ :=
  ∑ j, (Q.q i j + Q.q j i) * (l j:ℝ)

/-- The constant part of the difference of a quadratic polynomial along
the step `l`. -/
def quadLift (Q : _root_.FourTerm.Quad d) (l : Pt d) : ℝ :=
  (∑ i, Q.l i * (l i:ℝ)) + ∑ i, ∑ j, Q.q i j * (l i:ℝ) * (l j:ℝ)

lemma quad_bend (Q : _root_.FourTerm.Quad d) (l v : Pt d) :
    Q.eval (v + l) - Q.eval v = quadLift Q l + ∑ i, bend Q l i * (v i:ℝ) :=
  quad_diff Q l v

lemma step_wave (ζ : Residue J) (V : Matrix (Fin d) (Fin J.n) ℤ) (v : Pt d) :
    (dual J).χ ζ (step J V v) = wave (∑ j, rowAngle J V ζ j * (v j:ℝ)) :=
  dual_linear ζ V v

lemma Cell.value_spot (A : Cell J b) :
    A.value = spot (fun v => project J A.c + step J A.V v) (Progression.box A.m 1)
      (fun v => wave (A.Q.eval v)) := by
  funext y
  unfold Cell.value phase spot
  apply sum_congr rfl
  intro v _
  rw [map_add]
  rfl

/-- The correlation of the phase of a cell with its translate by a
progression step `l`, against a character: up to a factor of modulus one it
is a product of geometric sums over the overlap of the box with its
translate. -/
theorem cell_overlap (A : Cell J b) (ζ : Residue J) (l : Pt A.d)
    (hl : l ∈ Progression.box A.m 2) :
    ∃ z : ℂ, ‖z‖ = 1 ∧
      ∑ y, conj (A.value y) * A.value (y + step J A.V l) * (dual J).χ ζ y =
        z * ∏ j, ∑ t ∈ Icc (max (-(A.m j:ℤ)) (-(A.m j:ℤ) - l j))
            (min (A.m j:ℤ) ((A.m j:ℤ) - l j)),
          wave ((rowAngle J A.V ζ j + bend A.Q l j) * (t:ℝ)) := by
  refine ⟨(dual J).χ ζ (project J A.c) * wave (quadLift A.Q l),
    by rw [norm_mul,(dual J).norm,wave_norm,mul_one],?_⟩
  rw [A.value_spot]
  rw [spot_shift (step J A.V) (project J A.c) (Progression.box A.m 1)
    (Progression.box A.m 3 : Set (Pt A.d)) A.inj
    (fun v hv => mem_coe.mpr (Progression.box_mono (by norm_num) hv)) l
    (fun v hv => mem_coe.mpr (Progression.mem.mpr fun i => by
      have h1 := abs_le.mp (Progression.mem.mp hv i)
      have h2 := abs_le.mp (Progression.mem.mp hl i)
      rw [Pi.add_apply,Int.cast_add,abs_le]
      constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2]))
    (fun v => wave (A.Q.eval v)) ((dual J).χ ζ)]
  rw [← sum_filter,overlap_eq,mul_assoc,
    ← brick_sum (fun j => Icc (max (-(A.m j:ℤ)) (-(A.m j:ℤ) - l j))
      (min (A.m j:ℤ) ((A.m j:ℤ) - l j))) (quadLift A.Q l)
      (fun j => rowAngle J A.V ζ j + bend A.Q l j),mul_sum]
  apply sum_congr rfl
  intro v _
  have e1 : conj (wave (A.Q.eval v)) * wave (A.Q.eval (v + l)) =
      wave (A.Q.eval (v+l) - A.Q.eval v) := by
    rw [wave.sub,mul_comm]
  have e2 : (dual J).χ ζ (project J A.c + step J A.V v) =
      (dual J).χ ζ (project J A.c) * wave (∑ j, rowAngle J A.V ζ j * (v j:ℝ)) := by
    rw [(dual J).add,step_wave]
  have e3 : quadLift A.Q l + ∑ j, (rowAngle J A.V ζ j + bend A.Q l j) * (v j:ℝ) =
      (quadLift A.Q l + ∑ i, bend A.Q l i * (v i:ℝ)) + ∑ j, rowAngle J A.V ζ j * (v j:ℝ) := by
    simp only [add_mul,sum_add_distrib]
    ring
  rw [e1,e2,quad_bend,e3]
  simp only [wave.add]
  ring

end DX
end FourTerm
