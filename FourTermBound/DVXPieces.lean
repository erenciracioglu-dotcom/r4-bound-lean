module

public import FourTermBound.DVXLocate
public import FourTermBound.DVXRight
public import FourTermBound.DVXShell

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
variable {J : Box} {b E : ℝ} {nb nb' : ℕ} [NeZero nb] [NeZero nb']

/-- The left pieces of one type for a cell: one window `w` and, for each
tent `i`, a tested function `f i` equal to `w` times the tent of a
quadratic polynomial `R` on the slightly larger box of the cell (centre
`A.c`) and equal to zero elsewhere. -/
structure Pieces (A : Cell J b) (nb : ℕ) (E : ℝ) where
  w : Pt J.n → ℝ
  f : ZMod nb → Pt J.n → ℝ
  R : _root_.FourTerm.Quad A.d
  wcap : ∀ x, 0 ≤ w x ∧ w x ≤ 1
  wone : ∀ x v, v ∈ Progression.box A.m 1 →
    pad J x = Progression.point J A.V A.c v → w x = 1
  val : ∀ i x v, v ∈ Progression.box A.m (1+Mesh.slack b) →
    pad J x = Progression.point J A.V A.c v → f i x = w x * tent nb i (R.eval v)
  zero : ∀ i x, (∀ v ∈ Progression.box A.m (1+Mesh.slack b),
    pad J x ≠ Progression.point J A.V A.c v) → f i x = 0
  tested : ∀ i, Tested J.n (f i) (2*(A.d+J.n)) 1 E E

/-- Every cell has left pieces for every quadratic polynomial and every
number of tents, of size `exp (4 b^185 + κ)` when the number of tents is at
most `exp κ`. -/
theorem Cell.pieces (A : Cell J b) (hD : (10:ℝ)^600 ≤ b) (hn : (J.n:ℝ) ≤ b) (nb : ℕ)
    [NeZero nb] (R : _root_.FourTerm.Quad A.d) {κ : ℝ} (hκ : 0 ≤ κ)
    (hnb : (nb:ℝ) ≤ exp κ) :
    ∃ T : Pieces A nb (exp (4*b^185+κ)), T.R = R := by
  obtain ⟨w,hw,hw1,hT⟩ := A.wide_test hD hn A.c
  choose f hf hval hzero using fun i : ZMod nb =>
    hT (nb:ℝ) κ (tentPulse nb i) R (Nat.cast_nonneg nb) hκ hnb
  exact ⟨⟨w,f,R,hw,hw1,fun i x v hv he => hval i x v hv he,hzero,hf⟩,rfl⟩

lemma slack_le8 (b : ℝ) : 1 + Mesh.slack b ≤ 8 := by linarith only [Mesh.slack_le b]

lemma shift_point (A : Cell J b) (h₀ h σ : Residue J) (v l : Pt A.d)
    (hstep : step J A.V l = h - h₀) :
    project J A.c + step J A.V v - σ + h =
      (h₀ - σ) + project J A.c + step J A.V (v + l) := by
  rw [map_add,hstep]
  abel

/-- The translations that put `y` on a point of the cell itself. -/
def On (A : Cell J b) (s : Padded J) (y : Residue J) : Prop :=
  ∃ v ∈ Progression.box A.m 1,
    pad J (read J y + sect J s) = Progression.point J A.V A.c v

namespace Pieces
variable {A : Cell J b}

/-- The tents add up: the sum of the left pieces is the window. -/
lemma fsum_val (T : Pieces A nb E) (x : Pt J.n) (v : Pt A.d)
    (hv : v ∈ Progression.box A.m (1+Mesh.slack b))
    (he : pad J x = Progression.point J A.V A.c v) :
    ∑ i, T.f i x = T.w x * (fun _ : Pt A.d => (1:ℝ)) v := by
  rw [sum_congr rfl fun i _ => T.val i x v hv he,← mul_sum,tent_sum]

/-- Upper bound. For every `y` and `y'`, the sum over all translations of
(the sum of the right pieces at `y'`) times (the sum of the left pieces at
`y`) is at most the number of points of the slightly larger box. -/
theorem upper (T : Pieces A nb E) (h₀ y' y : Residue J) :
    ∑ s : Padded J, (∑ i' : ZMod nb', rpiece A nb' i' (h₀ - lower J s) y') *
      (∑ i, T.f i (read J y + sect J s)) ≤
      (Progression.box A.m (1+Mesh.slack b)).card := by
  have key := left_sum (f := fun x => ∑ i, T.f i x) (w := T.w) (φ := fun _ => 1)
    (slack_le8 b) A.proper (fun x v hv he => T.fsum_val x v hv he)
    (fun x hx => sum_eq_zero fun i _ => T.zero i x hx) y
    (fun s => ∑ i' : ZMod nb', rpiece A nb' i' (h₀ - lower J s) y')
  rw [key]
  refine (sum_le_sum (g := fun _ => (1:ℝ)) fun v _ => ?_).trans_eq (by
    rw [sum_const,nsmul_eq_mul,mul_one])
  have h1 := rpiece_sum_le (n := nb') A
    (h₀ - lower J (Progression.point J A.V A.c v - pad J (read J y))) y'
  have h2 := T.wcap (read J y + sect J (Progression.point J A.V A.c v - pad J (read J y)))
  rw [mul_one]
  exact (mul_le_mul h1 h2.2 h2.1 zero_le_one).trans_eq (mul_one 1)

/-- Lower bound. If the shift `h` differs from the anchor `h₀` by a step
`l` of twice the box, then the same sum, restricted to the translations
that put `y` on a point of the cell itself, is exactly the number of
points of the cell. -/
theorem low (T : Pieces A nb E) (h₀ h y : Residue J) (l : Pt A.d)
    (hl : l ∈ Progression.box A.m 2) (hstep : step J A.V l = h - h₀) :
    ∑ s : Padded J, (if On A s y then
        ∑ i' : ZMod nb', rpiece A nb' i' (h₀ - lower J s) (y + h) else 0) *
      (∑ i, T.f i (read J y + sect J s)) = (Progression.box A.m 1).card := by
  have key := left_sum (f := fun x => ∑ i, T.f i x) (w := T.w) (φ := fun _ => 1)
    (slack_le8 b) A.proper (fun x v hv he => T.fsum_val x v hv he)
    (fun x hx => sum_eq_zero fun i _ => T.zero i x hx) y
    (fun s => if On A s y then
      ∑ i' : ZMod nb', rpiece A nb' i' (h₀ - lower J s) (y + h) else 0)
  have hsub : Progression.box A.m 1 ⊆ Progression.box A.m (1+Mesh.slack b) :=
    Progression.box_mono (by linarith only [(Mesh.slack_pos b).le])
  have hpad (v : Pt A.d) :
      pad J (read J y + sect J (Progression.point J A.V A.c v - pad J (read J y))) =
        Progression.point J A.V A.c v := by
    rw [map_add,pad_sect]
    abel
  have hterm : ∀ v ∈ Progression.box A.m (1+Mesh.slack b),
      (if On A (Progression.point J A.V A.c v - pad J (read J y)) y then
        ∑ i' : ZMod nb', rpiece A nb' i'
          (h₀ - lower J (Progression.point J A.V A.c v - pad J (read J y))) (y + h) else 0) *
      (T.w (read J y + sect J (Progression.point J A.V A.c v - pad J (read J y))) * 1) =
      if v ∈ Progression.box A.m 1 then (1:ℝ) else 0 := by
    intro v hv
    have hp := hpad v
    generalize Progression.point J A.V A.c v - pad J (read J y) = σ at hp ⊢
    by_cases hv1 : v ∈ Progression.box A.m 1
    · have hon : On A σ y := ⟨v,hv1,hp⟩
      rw [ite_eq_left hon,ite_eq_left hv1,T.wone _ v hv1 hp,mul_one,mul_one]
      have hy := locate_read y σ hp
      have e : y + h = (h₀ - lower J σ) + project J A.c + step J A.V (v + l) := by
        rw [← shift_point A h₀ h (lower J σ) v l hstep,← hy]
      rw [e]
      exact rpiece_sum_at A _ (box_add3 hv1 hl)
    · have hoff : ¬ On A σ y := by
        rintro ⟨v',hv',he⟩
        rw [hp] at he
        have hvv := (A.proper.image (le_refl 8) A.c)
          (Progression.box_mono (slack_le8 b) hv)
          (Progression.box_mono (by norm_num) hv') he
        rw [hvv] at hv1
        exact hv1 hv'
      rw [ite_eq_right hoff,ite_eq_right hv1,zero_mul]
  have h2 : ∑ v ∈ Progression.box A.m 1,
        (if v ∈ Progression.box A.m 1 then (1:ℝ) else 0) =
      ∑ v ∈ Progression.box A.m (1+Mesh.slack b),
        (if v ∈ Progression.box A.m 1 then (1:ℝ) else 0) :=
    sum_subset hsub (fun v _ hv => ite_eq_right hv)
  have h3 : ∑ v ∈ Progression.box A.m 1,
        (if v ∈ Progression.box A.m 1 then (1:ℝ) else 0) =
      ∑ _v ∈ Progression.box A.m 1, (1:ℝ) :=
    sum_congr rfl (fun v hv => ite_eq_left hv)
  rw [key]
  exact (sum_congr rfl hterm).trans (h2.symm.trans (h3.trans (by
    rw [sum_const,nsmul_eq_mul,mul_one])))

/-- Near-constancy. Under the template identity for the character `ξ` on
the box of the cell, two points that carry the same piece (the same
translation and the same two tents, both pieces positive, both points on
the cell itself) have close values of the character. -/
theorem near (T : Pieces A nb E) (h₀ h : Residue J) (l : Pt A.d)
    (hl : l ∈ Progression.box A.m 2) (hstep : step J A.V l = h - h₀)
    (ξ : Residue J) (κ₀ : ℂ) (hκ : ‖κ₀‖ = 1) {ε : ℝ}
    (htemp : ∀ v ∈ Progression.box A.m 1, ‖(dual J).χ ξ (step J A.V v) -
      κ₀ * wave (T.R.eval v) * wave ((negQuad A.Q).eval (v + l))‖ ≤ ε)
    (i : ZMod nb) (i' : ZMod nb') (s : Padded J) {y y' : Residue J}
    (hy : On A s y) (hy' : On A s y')
    (hf : 0 < T.f i (read J y + sect J s)) (hf' : 0 < T.f i (read J y' + sect J s))
    (hr : 0 < rpiece A nb' i' (h₀ - lower J s) (y + h))
    (hr' : 0 < rpiece A nb' i' (h₀ - lower J s) (y' + h)) :
    ‖(dual J).χ ξ y - (dual J).χ ξ y'‖ ≤ 2*ε + 16/(nb:ℝ) + 16/(nb':ℝ) := by
  obtain ⟨v,hv,hp⟩ := hy
  obtain ⟨v',hv',hp'⟩ := hy'
  have hsub : Progression.box A.m 1 ⊆ Progression.box A.m (1+Mesh.slack b) :=
    Progression.box_mono (by linarith only [(Mesh.slack_pos b).le])
  rw [T.val i _ v (hsub hv) hp,T.wone _ v hv hp,one_mul] at hf
  rw [T.val i _ v' (hsub hv') hp',T.wone _ v' hv' hp',one_mul] at hf'
  have ey := locate_read y s hp
  have ey' := locate_read y' s hp'
  rw [ey,shift_point A h₀ h (lower J s) v l hstep,rpiece_at A i' _ (box_add3 hv hl)] at hr
  rw [ey',shift_point A h₀ h (lower J s) v' l hstep,rpiece_at A i' _ (box_add3 hv' hl)] at hr'
  have c1 := tent_close hf hf'
  have c2 := tent_close hr hr'
  have t1 := htemp v hv
  have t2 := htemp v' hv'
  have hχ (u : Pt A.d) : (dual J).χ ξ (project J A.c + step J A.V u - lower J s) =
      (dual J).χ ξ (project J A.c - lower J s) * (dual J).χ ξ (step J A.V u) := by
    rw [← (dual J).add]
    congr 1
    abel
  rw [ey,ey',hχ v,hχ v',← mul_sub,norm_mul,(dual J).norm,one_mul]
  have hab : ‖κ₀ * wave (T.R.eval v) * wave ((negQuad A.Q).eval (v + l)) -
      κ₀ * wave (T.R.eval v') * wave ((negQuad A.Q).eval (v' + l))‖ ≤
      16/(nb:ℝ) + 16/(nb':ℝ) := by
    have e2 : κ₀ * wave (T.R.eval v) * wave ((negQuad A.Q).eval (v + l)) -
        κ₀ * wave (T.R.eval v') * wave ((negQuad A.Q).eval (v' + l)) =
        κ₀ * ((wave (T.R.eval v) - wave (T.R.eval v')) * wave ((negQuad A.Q).eval (v + l)) +
          wave (T.R.eval v') * (wave ((negQuad A.Q).eval (v + l)) -
            wave ((negQuad A.Q).eval (v' + l)))) := by ring
    rw [e2,norm_mul,hκ,one_mul]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul,wave.norm,mul_one,one_mul]
    exact add_le_add c1 c2
  have e3 : (dual J).χ ξ (step J A.V v) - (dual J).χ ξ (step J A.V v') =
      ((dual J).χ ξ (step J A.V v) -
        κ₀ * wave (T.R.eval v) * wave ((negQuad A.Q).eval (v + l))) +
      (κ₀ * wave (T.R.eval v) * wave ((negQuad A.Q).eval (v + l)) -
        κ₀ * wave (T.R.eval v') * wave ((negQuad A.Q).eval (v' + l))) -
      ((dual J).χ ξ (step J A.V v') -
        κ₀ * wave (T.R.eval v') * wave ((negQuad A.Q).eval (v' + l))) := by ring
  rw [e3]
  have h4 := (norm_sub_le
    (((dual J).χ ξ (step J A.V v) -
        κ₀ * wave (T.R.eval v) * wave ((negQuad A.Q).eval (v + l))) +
      (κ₀ * wave (T.R.eval v) * wave ((negQuad A.Q).eval (v + l)) -
        κ₀ * wave (T.R.eval v') * wave ((negQuad A.Q).eval (v' + l))))
    ((dual J).χ ξ (step J A.V v') -
        κ₀ * wave (T.R.eval v') * wave ((negQuad A.Q).eval (v' + l))))
  have h5 := norm_add_le
    ((dual J).χ ξ (step J A.V v) -
        κ₀ * wave (T.R.eval v) * wave ((negQuad A.Q).eval (v + l)))
    (κ₀ * wave (T.R.eval v) * wave ((negQuad A.Q).eval (v + l)) -
        κ₀ * wave (T.R.eval v') * wave ((negQuad A.Q).eval (v' + l)))
  linarith only [h4,h5,t1,t2,hab]

end Pieces

end DX
end FourTerm
