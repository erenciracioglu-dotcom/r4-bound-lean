module

public import FourTermBound.DVXTent
public import FourTermBound.DVXCellPhase
public import FourTermBound.DVXOverlapMain

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Matrix
namespace DX
open DG DC
variable {J : Box} {b : ℝ} {n : ℕ} [NeZero n]

/-- The right piece of a cell for a translation `t` and a tent `i`: on the
point `t + c + step u` of three times the box of the cell it is the tent of
the opposite phase of the cell at `u`; elsewhere it is zero. -/
def rpiece (A : Cell J b) (n : ℕ) (i : ZMod n) (t y : Residue J) : ℝ :=
  ∑ u ∈ Progression.box A.m 3,
    if t + project J A.c + step J A.V u = y then tent n i ((negQuad A.Q).eval u) else 0

omit [NeZero n] in
lemma rpiece_match (A : Cell J b) (t y : Residue J) :
    ((Progression.box A.m 3).filter
      (fun u => t + project J A.c + step J A.V u = y)).card ≤ 1 := by
  apply card_le_one.mpr
  intro u hu v hv
  rw [mem_filter] at hu hv
  have he : step J A.V u = step J A.V v :=
    add_left_cancel (hu.2.trans hv.2.symm)
  exact A.inj hu.1 hv.1 he

omit [NeZero n] in
/-- At a point of three times the box the right piece is the tent. -/
lemma rpiece_at (A : Cell J b) (i : ZMod n) (t : Residue J) {u : Pt A.d}
    (hu : u ∈ Progression.box A.m 3) :
    rpiece A n i t (t + project J A.c + step J A.V u) = tent n i ((negQuad A.Q).eval u) := by
  unfold rpiece
  rw [sum_eq_single u]
  · rw [ite_eq_left rfl]
  · intro v hv hne
    apply ite_eq_right
    intro he
    exact hne (A.inj hv hu (add_left_cancel he))
  · intro h
    exact absurd hu h

omit [NeZero n] in
lemma rpiece_cap (A : Cell J b) (i : ZMod n) (t y : Residue J) :
    0 ≤ rpiece A n i t y ∧ rpiece A n i t y ≤ 1 := by
  unfold rpiece
  rw [← sum_filter]
  constructor
  · exact sum_nonneg fun u _ => (tent_cap i _).1
  · have h1 := sum_le_sum (s := (Progression.box A.m 3).filter
      (fun u => t + project J A.c + step J A.V u = y))
      (fun u _ => (tent_cap i ((negQuad A.Q).eval u)).2)
    rw [sum_const,nsmul_eq_mul,mul_one] at h1
    have h2 : (((Progression.box A.m 3).filter
        (fun u => t + project J A.c + step J A.V u = y)).card : ℝ) ≤ 1 := by
      exact_mod_cast rpiece_match A t y
    exact h1.trans h2

/-- The right pieces of the tents add up to at most one, and to one on the
points of three times the box. -/
lemma rpiece_sum_le (A : Cell J b) (t y : Residue J) :
    ∑ i : ZMod n, rpiece A n i t y ≤ 1 := by
  unfold rpiece
  rw [sum_comm]
  have h (u : Pt A.d) : ∑ i : ZMod n, (if t + project J A.c + step J A.V u = y then
      tent n i ((negQuad A.Q).eval u) else 0) =
      if t + project J A.c + step J A.V u = y then 1 else 0 := by
    split
    · exact tent_sum _
    · exact sum_const_zero
  rw [sum_congr rfl fun u _ => h u,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast rpiece_match A t y

lemma rpiece_sum_at (A : Cell J b) (t : Residue J) {u : Pt A.d}
    (hu : u ∈ Progression.box A.m 3) :
    ∑ i : ZMod n, rpiece A n i t (t + project J A.c + step J A.V u) = 1 := by
  rw [sum_congr rfl fun i _ => rpiece_at A i t hu]
  exact tent_sum _

end DX
end FourTerm
