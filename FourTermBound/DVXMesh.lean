module

public import FourTermBound.DVXRankin
public import FourTermBound.DVXAnchorList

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
open DG DG.Pairing DC
variable {J : Box} {b : ℝ} {d : ℕ}

lemma residual_half (x : ℝ) : |residual x| ≤ 1/2 := by
  rw [residual,nearest,abs_le]
  have h1 := Int.floor_le (x+1/2)
  have h2 := Int.lt_floor_add_one (x+1/2)
  constructor
  · linarith only [h1,h2]
  · linarith only [h1,h2]

/-- One coordinate of the mesh: a number `ρ` that is small on the scale
`2m+1`, up to a factor `r ≥ 1`, is within half a mesh step of the mesh
point `z/(q(2m+1))`, and the integer `z` has size at most `r` on the scale
`q`. -/
lemma mesh_one (q : ℕ) (hq : 0 < q) (m : ℕ) (ρ r : ℝ) (hr : 1 ≤ r)
    (hρ : |ρ| * (2*(m:ℝ)+1) ≤ r/2) (hh : |ρ| ≤ 1/2) :
    ∃ z : ℤ, |ρ - (z:ℝ)/((q:ℝ)*(2*(m:ℝ)+1))| * (2*(m:ℝ)+1) ≤ 1/(2*(q:ℝ)) ∧
      scaleUp q z.natAbs ≤ r ∧ z.natAbs ≤ q*(2*m+1) := by
  have hQ : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hm : (0:ℝ) < 2*(m:ℝ)+1 := by positivity
  have hn : (0:ℝ) < (q:ℝ)*(2*(m:ℝ)+1) := mul_pos hQ hm
  have h0 := abs_sub_round (ρ*((q:ℝ)*(2*(m:ℝ)+1)))
  obtain ⟨h01,h02⟩ := abs_le.mp h0
  have hB : |ρ*((q:ℝ)*(2*(m:ℝ)+1))| = |ρ| * ((q:ℝ)*(2*(m:ℝ)+1)) := by
    rw [abs_mul,abs_of_pos hn]
  have hB1 := neg_abs_le (ρ*((q:ℝ)*(2*(m:ℝ)+1)))
  have hB2 := le_abs_self (ρ*((q:ℝ)*(2*(m:ℝ)+1)))
  rw [hB] at hB1 hB2
  have h6 : |((round (ρ*((q:ℝ)*(2*(m:ℝ)+1))) : ℤ) : ℝ)| ≤
      |ρ| * ((q:ℝ)*(2*(m:ℝ)+1)) + 1/2 :=
    abs_le.mpr ⟨by linarith only [h02,hB1],by linarith only [h01,hB2]⟩
  have h7 := mul_le_mul_of_nonneg_left hρ hQ.le
  have h8 := mul_le_mul_of_nonneg_right hh hn.le
  have h9 := mul_nonneg (sub_nonneg.mpr hq1) (sub_nonneg.mpr hr)
  have h10 := mul_nonneg (sub_nonneg.mpr hq1) hm.le
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  refine ⟨round (ρ*((q:ℝ)*(2*(m:ℝ)+1))),?_,?_,?_⟩
  · have e : ρ - ((round (ρ*((q:ℝ)*(2*(m:ℝ)+1))) : ℤ) : ℝ)/((q:ℝ)*(2*(m:ℝ)+1)) =
        (ρ*((q:ℝ)*(2*(m:ℝ)+1)) - ((round (ρ*((q:ℝ)*(2*(m:ℝ)+1))) : ℤ) : ℝ)) /
          ((q:ℝ)*(2*(m:ℝ)+1)) := by
      rw [sub_div,mul_div_cancel_right₀ _ hn.ne']
    rw [e,abs_div,abs_of_pos hn,div_mul_eq_mul_div,
      div_le_div_iff₀ hn (mul_pos two_pos hQ)]
    have h5 := mul_le_mul_of_nonneg_right h0 (mul_nonneg hm.le (mul_pos two_pos hQ).le)
    linarith only [h5]
  · unfold scaleUp
    rw [Nat.cast_natAbs,Int.cast_abs]
    apply max_le hr
    rw [div_le_iff₀ hQ]
    linarith only [h6,h7,h9,hq1,hr]
  · have hz3 : |((round (ρ*((q:ℝ)*(2*(m:ℝ)+1))) : ℤ) : ℝ)| ≤ (q:ℝ)*(2*(m:ℝ)+1) := by
      linarith only [h6,h8,h10,hm0]
    have hc : (((round (ρ*((q:ℝ)*(2*(m:ℝ)+1)))).natAbs : ℕ) : ℝ) ≤
        ((q*(2*m+1) : ℕ) : ℝ) := by
      rw [Nat.cast_natAbs,Int.cast_abs]
      push_cast
      exact hz3
    exact_mod_cast hc

lemma mesh_mem (q K : ℕ) (X : ℝ) (z : Fin d → ℤ) (r : Fin d → ℝ)
    (h2 : ∀ j, scaleUp q (z j).natAbs ≤ r j) (h3 : ∀ j, (z j).natAbs ≤ K)
    (hX : ∏ j, r j ≤ X) : z ∈ meshSet d q K X := by
  unfold meshSet
  rw [mem_filter,Fintype.mem_piFinset]
  refine ⟨fun j => ?_,(Finset.prod_le_prod₀ (fun j _ => (scaleUp_pos q _).le)
    (fun j _ => h2 j)).trans hX⟩
  have hj := h3 j
  rw [mem_Icc]
  omega

/-- The mesh. Numbers `ρ j` of absolute value at most one half that are
small on the scales `2 m j + 1`, up to factors `r j ≥ 1` of product at most
`X`, lie within half a step of a point of the mesh set. -/
lemma mesh_pick (q : ℕ) (hq : 0 < q) (m : Fin d → ℕ) (ρ r : Fin d → ℝ)
    (hr : ∀ j, 1 ≤ r j) (hρ : ∀ j, |ρ j| * (2*(m j:ℝ)+1) ≤ r j/2)
    (hh : ∀ j, |ρ j| ≤ 1/2) {X : ℝ} (hX : ∏ j, r j ≤ X) :
    ∃ z ∈ meshSet d q (q*(2*(∑ j, m j)+1)) X,
      ∀ j, |ρ j - (z j:ℝ)/((q:ℝ)*(2*(m j:ℝ)+1))| * (2*(m j:ℝ)+1) ≤ 1/(2*(q:ℝ)) := by
  choose z h1 h2 h3 using fun j => mesh_one q hq (m j) (ρ j) (r j) (hr j) (hρ j) (hh j)
  refine ⟨z,mesh_mem q _ X z r h2 (fun j => ?_) hX,h1⟩
  have hj : m j ≤ ∑ i, m i := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j)
  exact (h3 j).trans (Nat.mul_le_mul_left q (by omega))

/-- The left template of a cell for an anchor character `ξ₀` and a mesh
point `z`: the quadratic polynomial of the cell with the angles of the
anchor character and the mesh point added to its linear part. -/
def template (J : Box) (V : Matrix (Fin d) (Fin J.n) ℤ) (m : Fin d → ℕ)
    (Q : _root_.FourTerm.Quad d) (ξ₀ : Residue J) (q : ℕ) (z : Fin d → ℤ) :
    _root_.FourTerm.Quad d :=
  ⟨Q.c,fun j => Q.l j + rowAngle J V ξ₀ j + (z j:ℝ)/((q:ℝ)*(2*(m j:ℝ)+1)),Q.q⟩

lemma template_eval (V : Matrix (Fin d) (Fin J.n) ℤ) (m : Fin d → ℕ)
    (Q : _root_.FourTerm.Quad d) (ξ₀ : Residue J) (q : ℕ) (z : Fin d → ℤ) (v : Pt d) :
    (template J V m Q ξ₀ q z).eval v = Q.eval v + (∑ j, rowAngle J V ξ₀ j * (v j:ℝ)) +
      ∑ j, (z j:ℝ)/((q:ℝ)*(2*(m j:ℝ)+1)) * (v j:ℝ) := by
  simp only [template,_root_.FourTerm.Quad.eval,add_mul,sum_add_distrib]
  ring

/-- The identity (7) with the mesh. On the box of a cell, a character `ξ`
whose angles relative to `ξ₀`, bent by the step `l`, are within half a
mesh step of the mesh point `z` is, up to the error `2d/q`, a constant
times the left template at `v` times the opposite phase of the cell at
`v + l`. -/
theorem template_identity (V : Matrix (Fin d) (Fin J.n) ℤ) (m : Fin d → ℕ)
    (Q : _root_.FourTerm.Quad d) (ξ ξ₀ : Residue J) (l : Pt d) (q : ℕ) (hq : 0 < q)
    (z : Fin d → ℤ)
    (hz : ∀ j, |residual (rowAngle J V (ξ - ξ₀) j + bend Q l j) -
      (z j:ℝ)/((q:ℝ)*(2*(m j:ℝ)+1))| * (2*(m j:ℝ)+1) ≤ 1/(2*(q:ℝ)))
    (v : Pt d) (hv : v ∈ Progression.box m 1) :
    ‖(dual J).χ ξ (step J V v) - wave (quadLift Q l) *
      wave ((template J V m Q ξ₀ q z).eval v) * wave ((negQuad Q).eval (v + l))‖ ≤
      2*(d:ℝ)/(q:ℝ) := by
  have hQ : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have e1 : (dual J).χ ξ (step J V v) =
      (dual J).χ ξ₀ (step J V v) * (dual J).χ (ξ - ξ₀) (step J V v) := by
    rw [(dual J).symm ξ,(dual J).symm ξ₀,(dual J).symm (ξ - ξ₀),← (dual J).add]
    congr 1
    abel
  have hsum : ∑ j, (rowAngle J V (ξ - ξ₀) j + bend Q l j) * (v j:ℝ) =
      (∑ j, (residual (rowAngle J V (ξ - ξ₀) j + bend Q l j) -
        (z j:ℝ)/((q:ℝ)*(2*(m j:ℝ)+1))) * (v j:ℝ)) +
      (∑ j, (z j:ℝ)/((q:ℝ)*(2*(m j:ℝ)+1)) * (v j:ℝ)) +
      ∑ j, ((nearest (rowAngle J V (ξ - ξ₀) j + bend Q l j) : ℤ) : ℝ) * (v j:ℝ) := by
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    unfold residual
    ring
  have hbend : ∑ j, (rowAngle J V (ξ - ξ₀) j + bend Q l j) * (v j:ℝ) =
      (∑ j, rowAngle J V (ξ - ξ₀) j * (v j:ℝ)) + ∑ j, bend Q l j * (v j:ℝ) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => add_mul _ _ _
  have hqb := quad_bend Q l v
  have hcast : ((∑ j, nearest (rowAngle J V (ξ - ξ₀) j + bend Q l j) * v j : ℤ) : ℝ) =
      ∑ j, ((nearest (rowAngle J V (ξ - ξ₀) j + bend Q l j) : ℤ) : ℝ) * (v j:ℝ) := by
    rw [Int.cast_sum]
    exact sum_congr rfl fun j _ => Int.cast_mul _ _
  have hE : (∑ j, rowAngle J V ξ₀ j * (v j:ℝ)) + ∑ j, rowAngle J V (ξ - ξ₀) j * (v j:ℝ) =
      (template J V m Q ξ₀ q z).eval v + (negQuad Q).eval (v + l) + quadLift Q l +
        (∑ j, (residual (rowAngle J V (ξ - ξ₀) j + bend Q l j) -
          (z j:ℝ)/((q:ℝ)*(2*(m j:ℝ)+1))) * (v j:ℝ)) +
        ((∑ j, nearest (rowAngle J V (ξ - ξ₀) j + bend Q l j) * v j : ℤ) : ℝ) := by
    rw [template_eval,negQuad_eval,hcast]
    linarith only [hsum,hbend,hqb]
  have hL : (dual J).χ ξ (step J V v) = wave ((∑ j, rowAngle J V ξ₀ j * (v j:ℝ)) +
      ∑ j, rowAngle J V (ξ - ξ₀) j * (v j:ℝ)) := by
    rw [e1,step_wave,step_wave,wave.add]
  have hchi : (dual J).χ ξ (step J V v) = wave (quadLift Q l) *
      wave ((template J V m Q ξ₀ q z).eval v) * wave ((negQuad Q).eval (v + l)) *
      wave (∑ j, (residual (rowAngle J V (ξ - ξ₀) j + bend Q l j) -
          (z j:ℝ)/((q:ℝ)*(2*(m j:ℝ)+1))) * (v j:ℝ)) := by
    rw [hL,hE,wave.add,wave.add,wave.add,wave.add,wave.integer,mul_one]
    ring
  have hfac : wave (quadLift Q l) *
      wave ((template J V m Q ξ₀ q z).eval v) * wave ((negQuad Q).eval (v + l)) *
      wave (∑ j, (residual (rowAngle J V (ξ - ξ₀) j + bend Q l j) -
          (z j:ℝ)/((q:ℝ)*(2*(m j:ℝ)+1))) * (v j:ℝ)) -
      wave (quadLift Q l) *
      wave ((template J V m Q ξ₀ q z).eval v) * wave ((negQuad Q).eval (v + l)) =
      wave (quadLift Q l) *
      wave ((template J V m Q ξ₀ q z).eval v) * wave ((negQuad Q).eval (v + l)) *
      (wave (∑ j, (residual (rowAngle J V (ξ - ξ₀) j + bend Q l j) -
          (z j:ℝ)/((q:ℝ)*(2*(m j:ℝ)+1))) * (v j:ℝ)) - 1) := by
    ring
  rw [hchi,hfac]
  simp only [norm_mul,wave.norm,one_mul]
  refine (wave.upper _).trans ?_
  have hterm : ∀ j ∈ (univ : Finset (Fin d)),
      |(residual (rowAngle J V (ξ - ξ₀) j + bend Q l j) -
        (z j:ℝ)/((q:ℝ)*(2*(m j:ℝ)+1))) * (v j:ℝ)| ≤ 1/(2*(q:ℝ))/2 := by
    intro j _
    have hvj : |(v j:ℝ)| ≤ (m j:ℝ) := by
      have h := (mem_one.mp hv) j
      exact_mod_cast h
    rw [abs_mul]
    have h1 := mul_le_mul_of_nonneg_left hvj (abs_nonneg
      (residual (rowAngle J V (ξ - ξ₀) j + bend Q l j) - (z j:ℝ)/((q:ℝ)*(2*(m j:ℝ)+1))))
    linarith only [h1,hz j,abs_nonneg
      (residual (rowAngle J V (ξ - ξ₀) j + bend Q l j) - (z j:ℝ)/((q:ℝ)*(2*(m j:ℝ)+1)))]
  have hsumle : |∑ j, (residual (rowAngle J V (ξ - ξ₀) j + bend Q l j) -
      (z j:ℝ)/((q:ℝ)*(2*(m j:ℝ)+1))) * (v j:ℝ)| ≤ (d:ℝ) * (1/(2*(q:ℝ))/2) :=
    (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hterm).trans_eq (by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]))
  have hc : 1/(2*(q:ℝ)) * (2*(q:ℝ)) = 1 := one_div_mul_cancel (mul_pos two_pos hQ).ne'
  have hc' : (d:ℝ) * (1/(2*(q:ℝ)) * (2*(q:ℝ))) = (d:ℝ) := by rw [hc,mul_one]
  have h9 := mul_le_mul_of_nonneg_right hsumle hQ.le
  rw [le_div_iff₀ hQ]
  linarith only [h9,hc']

/-- Templates for one cell. For a bounded real function `I`, a level `τ`
and a mesh scale `q` there is a list of at most `2/τ^2` anchors such that
every pair (translation `h`, character `ξ`) whose coefficient against the
cell has size at least `τ` has an anchor `a`, a step `l` of the cell with
`h - a.1` equal to that step, and a point `z` of the mesh set, with the
character on the box of the cell equal, up to the error `2d/q`, to a
constant times the left template at `v` times the opposite phase of the
cell at `v + l`. -/
theorem cell_templates (A : Cell J b) {I : Residue J → ℝ} (hI : ∀ y, |I y| ≤ 1)
    {τ : ℝ} (hτ : 0 < τ) (q : ℕ) (hq : 0 < q) :
    ∃ L : Finset (Residue J × Residue J), (L.card:ℝ) * τ^2 ≤ 2 ∧
      ∀ h ξ : Residue J, τ ≤ ‖(dual J).coeff (fun x => A.value x * (I (x+h):ℂ)) ξ‖ →
        ∃ a ∈ L, ∃ l ∈ Progression.box A.m 2, step J A.V l = h - a.1 ∧
          ∃ z ∈ meshSet A.d q (q*(2*(∑ j, A.m j)+1)) (2/τ^2),
            ∀ v ∈ Progression.box A.m 1,
              ‖(dual J).χ ξ (step J A.V v) - wave (quadLift A.Q l) *
                wave ((template J A.V A.m A.Q a.2 q z).eval v) *
                wave ((negQuad A.Q).eval (v + l))‖ ≤ 2*(A.d:ℝ)/(q:ℝ) := by
  obtain ⟨L,hcard,hcov⟩ := cell_anchors A hI hτ
  refine ⟨L,hcard,fun h ξ hh => ?_⟩
  obtain ⟨a,ha,l,hl,hstep,r,h1,h2,h3⟩ := hcov h ξ hh
  have hX : ∏ j, r j ≤ 2/τ^2 := by
    rw [le_div_iff₀ (pow_pos hτ 2)]
    linarith only [h3]
  obtain ⟨z,hz,hmesh⟩ := mesh_pick q hq A.m
    (fun j => residual (rowAngle J A.V (ξ - a.2) j + bend A.Q l j)) r h1 h2
    (fun j => residual_half _) hX
  exact ⟨a,ha,l,hl,hstep,z,hz,fun v hv =>
    template_identity A.V A.m A.Q ξ a.2 l q hq z hmesh v hv⟩

end DX
end FourTerm
