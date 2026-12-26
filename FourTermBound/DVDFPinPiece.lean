module

public import FourTermBound.DVDFPinCap

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DF.Tensor
open Function
variable {α β κ Ω : Type} [DecidableEq α] [DecidableEq β]
  {μ : β → Measure α} {ν : Measure Ω} {a : Ω → ℝ} {X : Ω → β → α}
  {s t : Finset β} {i : β} {k q : ℕ} {C L R ε : ℝ}

namespace Peel
variable {u : Finset β} {w y z : β → α} {x : Ω} {r j : ℕ} {B M : ℝ}

variable [Fintype β] {f : (β → α) → ℝ}
omit [Fintype β] in
lemma pin_small (w : β → α) (h : Small μ ν X a (s \ t) k) :
    Small (pin μ t w) ν X a (s \ t) k := by
  intro u hu hk y
  have he : cylinder (pin μ t w) X u y = cylinder μ X u y := by
    ext x
    exact prod_congr rfl (fun i hi => by rw [pin,ite_eq_right (mem_sdiff.mp (hu hi)).2])
  rw [he]
  exact h u hu hk y

omit [Fintype β] in
lemma Piece.narrow (h : Piece μ ν X s B a t w) (hb : 100 ≤ B) : (t.card:ℝ) ≤ B^15 :=
  (Nat.cast_le.mpr (show t.card ≤ 2*⌈100*B⌉₊ from by have := h.cost; omega)).trans
    (count_pins hb)

lemma Piece.diffuse (h : Piece μ ν X s B a t w) (hp : Precision μ ν X B (j+1)) :
    Diffuse (pin μ t w) (restricted ν μ X t w) X
      (fun x => a x/amount μ ν X a t w) (s \ t) B := by
  have he := hp.fix (h.narrow hp.large) h.valid
  refine ⟨he.accuracy,he.more,?_,pin_small w h.local_bound⟩
  intro x hx
  have hb := hp.large
  have hm := (exp_pos _).trans h.large
  refine ⟨div_nonneg (h.weight x hx).1 hm.le,(div_le_iff₀ hm).mpr ((h.weight x hx).2.trans ?_)⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left h.large.le (exp_pos _).le)
  rw [← exp_add]
  exact one_le_exp (by linarith only [hb])


end Peel
end DF.Tensor
end FourTerm
