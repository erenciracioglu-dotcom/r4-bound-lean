module

public import FourTermBound.DVFiberSelect

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace FiberSum
open Matrix LinearMesh
namespace Split
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι]
  (e : α ↪ ι) (R : Matrix α ι ℤ) {d : ι → ℝ} {a Y δ : ℝ} {w : ι → ℤ → ℝ}

structure Ready (d : ι → ℝ) (w : ι → ℤ → ℝ) (Y a δ : ℝ) : Prop where
  output_scale : 0 < Y
  inputs : ∀ i, Sample (d i) a (w i)
  minor : Minor (core e R d Y) a
  bound : ∀ i j, |flank e R d Y i j| ≤ exp a
  positive : 0 ≤ δ
  small : δ ≤ 1
  mesh : ∀ i, ((left e R).det.natAbs:ℝ) ≤ δ*d (incl e i)

namespace Ready
variable {e R} (h : Ready e R d w Y a δ)
    {N : Matrix α (Free e) ℝ} {y y' : α → ℝ}
include h

omit [Fintype ι] in
lemma pivot : (left e R).det ≠ 0 := by
  by_contra hc
  have hh := h.minor.det
  rw [core,rescale_det,hc,Int.cast_zero,zero_mul,zero_div,abs_zero] at hh
  exact (exp_pos _).not_ge hh

omit [Fintype ι] in
lemma rows : ∀ i, Sample ((d ∘ e) i) a ((w ∘ e) i) := fun _ => h.inputs _
omit [Fintype ι] in
lemma free : ∀ i, Sample ((d ∘ incl e) i) a ((w ∘ incl e) i) := fun _ => h.inputs _

lemma cap (y : α → ℝ) :
    |solution e d w (core e R d Y) N y| ≤ exp (8*a) :=
  h.minor.output_cap (nodes h.rows).toShape (nodes h.free).toShape (LinearMesh.normalized h.free) _

lemma lip {r : ℝ} (hr : 0 ≤ r) (hy : ∀ i, |y i-y' i| ≤ r) :
    |solution e d w (core e R d Y) N y - solution e d w (core e R d Y) N y'| ≤ exp (79*a)*r :=
  h.minor.output_lip (nodes h.rows).toShape (nodes h.free).toShape (LinearMesh.normalized h.free) hr hy

lemma remove (hn : ∀ i j, |flank e R d Y i j-N i j| ≤ δ) (y : α → ℝ) :
    |solution e d w (core e R d Y) (flank e R d Y) y -
      solution e d w (core e R d Y) N y| ≤
        exp ((82+12*Fintype.card (Free e))*a)*δ := by
  apply (h.minor.output_delete (nodes h.rows).toShape (nodes h.free).toShape (LinearMesh.normalized h.free)
    h.positive hn y).trans
  have ha := h.minor.low
  have hm := count_exp (Fintype.card (Free e)) ha
  have hd := h.positive
  have he : 3 ≤ exp (2*a) := by linarith only [add_one_le_exp (2*a),ha]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul hm
    (mul_le_mul_of_nonneg_left he hd) (by positivity) (exp_pos _).le) (exp_pos _).le).trans
  rw [mul_comm δ,← mul_assoc (exp _) (exp _) δ,← mul_assoc (exp _) _ δ]
  apply mul_le_mul_of_nonneg_right _ hd
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith only [ha,mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card (Free e)))
    (by linarith only [ha] : 0 ≤ a)]

lemma direct (z : α → ℤ) :
    ∃ ε : ℝ, |ε| ≤ exp ((82+12*Fintype.card (Free e))*a)*δ ∧
      Y^Fintype.card α * event R d w z =
        if z ∈ R.mulVecLin.toAddMonoidHom.range then R.mulVecLin.toAddMonoidHom.range.index *
          (solution e d w (core e R d Y) (flank e R d Y) (target Y z)+ε) else 0 := by
  have hd (i) := (h.mesh i).trans (mul_le_of_le_one_left (h.inputs _).pos.le h.small)
  have hh := h.minor.integer_count h.pivot h.output_scale (nodes h.rows)
    (nodes h.free) h.bound hd h.positive h.mesh z
  rw [image_eq,← to_raw e R h.inputs] at hh
  exact hh

end Ready
end Split
end FiberSum
end FourTerm
