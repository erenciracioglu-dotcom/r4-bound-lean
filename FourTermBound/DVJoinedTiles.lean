module

public import FourTermBound.DVAxisTiles
public import FourTermBound.DVAxisJoin

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DL.Reindex
open Matrix MeasureTheory FiberSum FiberSum.Cover Grid Smoothing
open scoped ENNReal

variable {γ β : Type} {a q : ℕ} {ι : Type} (e : γ ⊕ β ≃ Fin a)

variable [Fintype γ] [Fintype β]

variable {D : β → ℝ} {M : Matrix γ γ ℝ} (X : (β → ℤ) → γ → ℝ)
  {F : Pt a → Vec a → ℝ≥0∞}

def first (x : Fin a → ι) (i : γ) := x (e (.inl i))
def last (x : Fin a → ι) (i : β) := x (e (.inr i))

def billet (D : β → ℝ) (F : Pt a → Vec a → ι)
    (u : Pt a) (l : β → ℤ) (x : γ → ℝ) :=
  F (join e (first e u) l) (join e x (scaled D l))

def framed (D : β → ℝ) (M : Matrix γ γ ℝ) (X : (β → ℤ) → γ → ℝ)
    (F : Pt a → Vec a → ℝ≥0∞) (u : Pt a) (t : γ → ℝ) :=
  ∑' l : β → ℤ, ∑' h : γ → ℤ,
    F (join e (first e u - h) l) (join e (M.mulVec (t+lift h) + X l) (scaled D l))

def spread (D : β → ℝ) (M : Matrix γ γ ℝ) (X : (β → ℤ) → γ → ℝ)
    (F : Pt a → Vec a → ℝ≥0∞) (u : Pt a) (t : γ → ℝ) :=
  ∑' l : β → ℤ, ∑' h : γ → ℤ, billet e D F u l (M.mulVec (t+lift h) + X l)

omit [Fintype β] in
lemma frame_sum (hq : 0 < q) (hp : ∀ x x', Matches q x x' → ∀ y, F x y = F x' y)
    (t : γ → ℝ) : (∑ u ∈ DQ.cube a q, framed e D M X F u t) =
    ∑ u ∈ DQ.cube a q, spread e D M X F u t := by
  unfold framed spread
  rw [exchange,exchange]
  apply tsum_congr
  intro l
  rw [exchange,exchange]
  apply tsum_congr
  intro h
  let f := fun u => billet e D F u l (M.mulVec (t + lift h) + X l)
  have hf : ∀ u u', Matches q u u' → f u = f u' :=
    fun _ _ he => hp _ _ (join_match e he l) _
  apply Eq.trans _ (shift_sum hq hf (join e (-h) 0))
  apply sum_congr rfl
  intro u _
  have he : first e (u + join e (-h) 0) = first e u - h := by
    ext i
    simp [first,sub_eq_add_neg]
  simp only [f,billet,he]

lemma spread_meas (hf : ∀ u, Measurable (F u)) (u : Pt a) :
    Measurable (spread e D M X F u) := by
  apply Measurable.tsum
  intro l
  apply Measurable.tsum
  intro h
  exact ((hf _).comp (join_meas e (scaled D l))).comp
    ((continuous_const.matrix_mulVec (continuous_id.add continuous_const)).add
      continuous_const).measurable

variable [DecidableEq γ]

theorem spread_integral (hm : M.det ≠ 0) (hd : ∀ i, 0 < D i)
    (hf : ∀ u, Measurable (F u)) (u : Pt a) :
    ENNReal.ofReal (|M.det| * (∏ i, D i)⁻¹) *
      (∫⁻ t in cube γ, spread e D M X F u t) =
    ∫⁻ y, ∫⁻ x, billet e D F u (code D y) x := by
  have hj (l : β → ℤ) : Measurable (billet e D F u l) :=
    (hf _).comp (join_meas e (scaled D l))
  have hh (l : β → ℤ) :
      AEMeasurable (fun t => ∑' h : γ → ℤ,
        billet e D F u l (M.mulVec (t+lift h) + X l)) (volume.restrict (cube γ)) := by
    apply Measurable.aemeasurable
    apply Measurable.tsum
    intro h
    exact (hj _).comp ((continuous_const.matrix_mulVec (continuous_id.add continuous_const)).add
      continuous_const).measurable
  have hg := floor_cells hd fun l => ∫⁻ x, billet e D F u l x
  unfold spread
  rw [lintegral_tsum hh,hg]
  simp only [deck_cells hm (X _) (hj _), ENNReal.tsum_mul_left]
  have hpos := abs_pos.mpr hm
  rw [ENNReal.ofReal_mul hpos.le,mul_comm (ENNReal.ofReal |M.det|),mul_assoc,
    ← mul_assoc (ENNReal.ofReal |M.det|),ENNReal.mul_inv_cancel
      (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top,one_mul]

end DL.Reindex
end FourTerm
