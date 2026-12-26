module

public import FourTermBound.DVDACommon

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

def threshold (A : Finset G) (ε : ℝ) := ε^2*A.card/100

lemma degree_mass (h : ε*(A.card:ℝ)^2 ≤ count A B) (he : 0 < ε) :
    (A.card:ℝ)*(ε*A.card)^2 ≤ ∑ y ∈ A, degree A B y ^ 2 := by
  let t := ε*A.card
  have hp := sum_nonneg (s:=A) (fun y _ => sq_nonneg (degree A B y-t))
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,← sum_mul,← mul_sum]
    at hp
  have hc := mul_le_mul_of_nonneg_right h (show 0 ≤ t by unfold t; positivity)
  unfold count t at hc
  unfold t at hp
  linarith only [hp,hc]

lemma good_vertex (h : ε*(A.card:ℝ)^2 ≤ count A B) (he : 0 < ε) (ha : A.Nonempty) :
    ∃ y ∈ A, (ε*A.card)^2/2 ≤ degree A B y^2 - 50*loss A B (near A B y) (threshold A ε) := by
  let f (y : G) := degree A B y^2 - 50*loss A B (near A B y) (threshold A ε)
  obtain ⟨y,hy,hm⟩ := exists_max_image A f ha
  have h0 : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr ha
  refine ⟨y,hy,?_⟩
  apply le_of_mul_le_mul_left _ h0
  apply le_trans _ (show ∑ z ∈ A, f z ≤ (A.card:ℝ)*f y from
    (sum_le_sum hm).trans_eq (by rw [sum_const,nsmul_eq_mul]))
  unfold f
  rw [sum_sub_distrib,← mul_sum]
  have hl := sum_loss A B (show 0 ≤ threshold A ε by unfold threshold; positivity)
  unfold threshold at hl ⊢
  linarith only [degree_mass h he,hl]

theorem choose_set (h : ε*(A.card:ℝ)^2 ≤ count A B) (he : 0 < ε) (ha : A.Nonempty) :
    ∃ U ⊆ A, ε*A.card/2 ≤ U.card ∧
      50*loss A B U (threshold A ε) ≤ (U.card:ℝ)^2 := by
  obtain ⟨y,_,hh⟩ := good_vertex h he ha
  let U := near A B y
  change _ ≤ (U.card:ℝ)^2-50*loss A B U (threshold A ε) at hh
  refine ⟨U,near_sub _ _ _,?_,by linarith only [hh,sq_nonneg (ε*A.card)]⟩
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (Nat.cast_nonneg _)
  linarith only [hh,loss_nonneg A B U (threshold A ε),sq_nonneg (ε*A.card)]

end DG.Walk
end FourTerm
