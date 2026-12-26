module

public import FourTermBound.DVXCell
public import FourTermBound.DVXSpot
public import FourTermBound.DVXGeo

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
variable {J : Box} {d : ℕ}

/-- The difference of a quadratic polynomial along a fixed step is affine. -/
lemma quad_diff (Q : _root_.FourTerm.Quad d) (l v : Pt d) :
    Q.eval (v + l) - Q.eval v =
      ((∑ i, Q.l i * (l i:ℝ)) + ∑ i, ∑ j, Q.q i j * (l i:ℝ) * (l j:ℝ)) +
        ∑ i, (∑ j, (Q.q i j + Q.q j i) * (l j:ℝ)) * (v i:ℝ) := by
  have h0 : ∑ i, Q.l i * (((v + l) i:ℤ):ℝ) =
      (∑ i, Q.l i * (v i:ℝ)) + ∑ i, Q.l i * (l i:ℝ) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by
      rw [Pi.add_apply,Int.cast_add]
      ring
  have h1 : ∑ i, ∑ j, Q.q i j * (((v + l) i:ℤ):ℝ) * (((v + l) j:ℤ):ℝ) =
      (∑ i, ∑ j, Q.q i j * (v i:ℝ) * (v j:ℝ)) + (∑ i, ∑ j, Q.q i j * (v i:ℝ) * (l j:ℝ)) +
        (∑ i, ∑ j, Q.q i j * (l i:ℝ) * (v j:ℝ)) + ∑ i, ∑ j, Q.q i j * (l i:ℝ) * (l j:ℝ) := by
    simp only [← sum_add_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      rw [Pi.add_apply,Pi.add_apply,Int.cast_add,Int.cast_add]
      ring
  have h2 : ∑ i, ∑ j, Q.q i j * (l i:ℝ) * (v j:ℝ) =
      ∑ i, ∑ j, Q.q j i * (l j:ℝ) * (v i:ℝ) := sum_comm
  have h3 : ∑ i, (∑ j, (Q.q i j + Q.q j i) * (l j:ℝ)) * (v i:ℝ) =
      (∑ i, ∑ j, Q.q i j * (v i:ℝ) * (l j:ℝ)) + ∑ i, ∑ j, Q.q j i * (l j:ℝ) * (v i:ℝ) := by
    simp only [← sum_add_distrib,sum_mul]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  unfold _root_.FourTerm.Quad.eval
  rw [h0,h1,h3,h2]
  ring

/-- A character of the cyclic group read on an integer point. -/
lemma dual_project (ζ : Residue J) (u : Pt J.n) :
    (dual J).χ ζ (project J u) = wave (∑ i, ((ζ i).val:ℝ) * (u i:ℝ) / J.H i) := by
  rw [wave.sum]
  show ∏ i, DG.e (ζ i * ((u i:ℤ) : ZMod (J.H i))) = _
  apply prod_congr rfl
  intro i _
  have e : ζ i * ((u i:ℤ) : ZMod (J.H i)) =
      ((((ζ i).val:ℤ) * u i : ℤ) : ZMod (J.H i)) := by
    rw [Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val]
  rw [e,DG.e_int]
  push_cast
  rfl

/-- A character of the cyclic group along a progression is a wave of a
linear form in the progression coordinates. -/
lemma dual_linear (ζ : Residue J) (V : Matrix (Fin d) (Fin J.n) ℤ) (v : Pt d) :
    (dual J).χ ζ (project J (vecMul v V)) =
      wave (∑ j, (∑ i, ((ζ i).val:ℝ) * (V j i:ℝ) / J.H i) * (v j:ℝ)) := by
  rw [dual_project]
  congr 1
  have e (i : Fin J.n) : ((vecMul v V i:ℤ):ℝ) = ∑ j, (v j:ℝ) * (V j i:ℝ) := by
    simp only [vecMul,dotProduct,Int.cast_sum,Int.cast_mul]
  simp only [e,mul_sum,sum_div,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

/-- The points of a box whose translate by `l` stays in the box form a
product of intervals. -/
lemma overlap_eq (m : Fin d → ℕ) (l : Pt d) :
    (Progression.box m 1).filter (fun v => v + l ∈ Progression.box m 1) =
      Fintype.piFinset (fun i =>
        Icc (max (-(m i:ℤ)) (-(m i:ℤ) - l i)) (min (m i:ℤ) ((m i:ℤ) - l i))) := by
  ext v
  simp only [mem_filter,mem_one,Fintype.mem_piFinset,mem_Icc,Pi.add_apply]
  constructor
  · rintro ⟨h1,h2⟩ i
    have a1 := abs_le.mp (h1 i)
    have a2 := abs_le.mp (h2 i)
    omega
  · intro h
    refine ⟨fun i => ?_,fun i => ?_⟩
    · have a := h i
      rw [abs_le]
      omega
    · have a := h i
      rw [abs_le]
      omega

end DX
end FourTerm
