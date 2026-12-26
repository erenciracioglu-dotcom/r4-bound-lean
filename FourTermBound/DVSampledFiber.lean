module

public import FourTermBound.DVFiberReady
public import FourTermBound.DVNodeTent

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

namespace Ready
variable {e R} {N : Matrix α (Free e) ℝ}

theorem compare (h : Ready e R d w Y a δ)
    (hn : ∀ i j, |flank e R d Y i j-N i j| ≤ δ) (z : α → ℤ) :
    ∃ ε : ℝ, |ε| ≤ exp ((83+12*Fintype.card ι)*a)*δ ∧
      Y^Fintype.card α * event R d w z =
        if z ∈ R.mulVecLin.toAddMonoidHom.range then R.mulVecLin.toAddMonoidHom.range.index *
          (solution e d w (core e R d Y) N (target Y z)+ε) else 0 := by
  obtain ⟨ε,hε,he⟩ := h.direct z
  refine ⟨solution e d w (core e R d Y) (flank e R d Y) (target Y z) -
    solution e d w (core e R d Y) N (target Y z) + ε,?_,?_⟩
  · apply (abs_add_le _ _).trans
    apply (add_le_add (h.remove hn (target Y z)) hε).trans
    rw [← add_mul,← two_mul]
    apply mul_le_mul_of_nonneg_right _ h.positive
    apply (mul_le_mul_of_nonneg_right
      (by linarith only [add_one_le_exp a,h.minor.low] : 2 ≤ exp a) (exp_pos _).le).trans
    have hc : Fintype.card (Free e) ≤ Fintype.card ι :=
      Fintype.card_le_of_injective (incl e) Subtype.val_injective
    have hh := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hc)
      (by linarith only [h.minor.low] : 0 ≤ a)
    rw [← exp_add,exp_le_exp]
    linarith only [hh]
  rw [he,← add_assoc,add_sub_cancel]

end Ready
end Split
end FiberSum

end FourTerm
