module

public import FourTermBound.DVDAWalks
public import FourTermBound.DVDAChoose

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DG.Walk
variable {G : Type} [AddCommGroup G] {A B U S : Finset G}
  {x y z : G} {a b r s t ε : ℝ}

open scoped Pointwise
variable [DecidableEq G]

lemma distinct (A B U : Finset G) (hr : 0 ≤ r) :
    let S := keep A B U r
    ((S-S).card:ℝ) * ((U.card:ℝ)/2*r^2) ≤ (B.card:ℝ)^4 := by
  intro S
  have hh (w) (hw : w ∈ S-S) : (U.card:ℝ)/2*r^2 ≤ (paths B w).card := by
    obtain ⟨x,hx,z,hz,rfl⟩ := Finset.mem_sub.mp hw
    exact (many hx hz hr).trans (Nat.cast_le.mpr (encode _ _ _ _ _ _))
  simpa only [sum_const,nsmul_eq_mul] using (sum_le_sum hh).trans (total B (S-S))

theorem select (ha : A.Nonempty) (he : 0 < ε) (h : ε*(A.card:ℝ)^2 ≤ count A B) :
    ∃ S ⊆ A, ε*A.card/4 ≤ S.card ∧
      ((S-S).card:ℝ) * ((ε*A.card/4)*(threshold A ε)^2) ≤ (B.card:ℝ)^4 := by
  obtain ⟨U,hu,hl,hc⟩ := choose_set h he ha
  have hp : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr ha
  have hs := keep_large hc (lt_of_lt_of_le (by positivity) hl)
  refine ⟨keep A B U (threshold A ε),(keep_sub _ _ _ _).trans hu,by linarith only [hs,hl],?_⟩
  apply le_trans _ (distinct A B U (show 0 ≤ threshold A ε by unfold threshold; positivity))
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (by linarith only [hl]) (sq_nonneg _)) (Nat.cast_nonneg _)

end DG.Walk
end FourTerm
