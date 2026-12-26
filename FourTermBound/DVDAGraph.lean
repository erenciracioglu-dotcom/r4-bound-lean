module

public import FourTermBound.DVDAHigh
public import FourTermBound.DVDASelect
public import FourTermBound.DVDAEdgeCost

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open scoped ComplexConjugate
namespace DG.Derivatives
open Pairing
variable {G : Type} [AddCommGroup G] [Fintype G]
  {C : Pairing G} {f : G → ℂ} {x y z : G × G} {A : Finset (G × G)} {t ε r b : ℝ}

open scoped Pointwise

structure Network (C : Pairing G) (f : G → ℂ) (r : ℝ) (A : Finset (G × G)) : Prop where
  positive : 0 < r
  small : r ≤ 1/100
  active : A ⊆ level C f r
  size : r^3*Fintype.card G ≤ A.card
  diff : r^15*(A-A).card ≤ Fintype.card G

theorem network (hf : ∀ x, ‖f x‖ ≤ 1) (ht : 0 < t) (hu : t ≤ 1/100)
    (hc : t ≤ C.cube f) :
    ∃ S, Network C f (t^2/8) S := by
  let r := t^2/8
  let A := level C f (t/2)
  let B := level C f r
  have hr : 0 < r := by unfold r; positivity
  have hh : r ≤ t/2 := by
    unfold r
    linarith only [ht,mul_le_mul_of_nonneg_right hu ht.le]
  have he : r ≤ 1/100 := by linarith only [hh,hu]
  have hn : 0 < (Fintype.card G:ℝ) := by exact_mod_cast Fintype.card_pos
  have hs : r * Fintype.card G ≤ (A.card:ℝ) :=
    (mul_le_mul_of_nonneg_right hh hn.le).trans (level_size hf ht hc)
  have ha : A.Nonempty := card_pos.mp (by
    exact_mod_cast (mul_pos hr hn).trans_le hs)
  obtain ⟨S,hS,hp,hq⟩ := Walk.select (B:=B) ha hr (dense hf ht (Subset.refl _))
  refine ⟨S,hr,he,?_,(Walk.density_cost hr he hn hs).1.trans hp,?_⟩
  · exact fun x hx => mem.mpr (hh.trans (mem.mp (hS hx)))
  exact Walk.diff_cost hr he hn hs (weak C hf r) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) hq

lemma Network.nonempty (h : Network C f r A) : A.Nonempty := by
  have hr := h.positive
  have hn : 0 < (Fintype.card G:ℝ) := by exact_mod_cast Fintype.card_pos
  exact card_pos.mp (by exact_mod_cast (lt_of_lt_of_le (by positivity : (0:ℝ) < r^3*Fintype.card G) h.size))

end DG.Derivatives
end FourTerm
