module

public import FourTermBound.DVDAUntwist
public import FourTermBound.DVDAExpand

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open scoped ComplexConjugate
namespace DG.Skew
variable {G : Type} [AddCommGroup G] {A B D : Finset G} {a b c : G → ℂ}
  {x y w z : G} {L t : ℝ}

variable {H : Type} [AddCommGroup H] [Fintype H] {u : G →+ H}
  {E : Finset G} (C : Pairing H)

lemma flat (hu : Set.InjOn u E) (hs : B ⊆ E)
    (he : ∀ x ∈ B, ∀ y ∈ B, x+y ∈ E) (c : G → ℂ) :
    ∃ ξ, Flat B c ((B.card:ℝ) * ‖coeff C u E c ξ‖) := by
  obtain ⟨ξ,_,hm⟩ := exists_max_image univ (fun ξ => ‖coeff C u E c ξ‖) univ_nonempty
  refine ⟨ξ,fun a b ha hb => ?_⟩
  have hv : Set.InjOn (⇑(-u)) B := fun x hx y hy hh =>
    hu (hs hx) (hs hy) (neg_injective hh)
  have ht := cross C hv ha hb
  apply le_of_mul_le_mul_left _ (by exact_mod_cast Fintype.card_pos : (0:ℝ) < Fintype.card H)
  rw [← Complex.norm_natCast,← norm_mul,expand C hu he]
  apply (norm_sum_le _ _).trans
  simp only [norm_mul,Complex.norm_natCast]
  rw [mul_comm (B.card:ℝ),mul_left_comm (Fintype.card H:ℝ)]
  apply le_trans _ (mul_le_mul_of_nonneg_left ht (norm_nonneg (coeff C u E c ξ)))
  rw [mul_sum]
  exact sum_le_sum fun η hη => mul_le_mul_of_nonneg_right (hm η hη) (by positivity)

lemma scale {p q v w s : ℝ} (hp : 0 < p) (hq : 0 ≤ q)
    (hs : 0 ≤ s) (he : t*p^2 ≤ v) (ht : 0 ≤ t)
    (hh : v^3 ≤ p*q^3*(p*s)) (hd : q ≤ w*p) : t^3*p ≤ w^3*s := by
  have hl := (pow_le_pow_left₀ (by positivity) he 3).trans hh
  have hu := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq hd 3) hp.le) (mul_nonneg hp.le hs)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < p^5)
  linarith only [hl,hu]

theorem extract (K : Form G) (hd : Domain B D c) (ha : UnitOn B a) (hb : UnitOn B b)
    (hc : ∀ x, ‖c x‖ ≤ 1) (hu : Set.InjOn u E) (hs : B ⊆ E) (hn : B.Nonempty)
    (he : ∀ x ∈ B, ∀ y ∈ B, x+y ∈ E)
    (ht : 0 ≤ t) (hh : t*(B.card:ℝ)^2 ≤ ‖twist K B a b c‖) (hl : (D.card:ℝ) ≤ L*B.card) :
    ∃ ξ, t^3*(B.card:ℝ) ≤ L^3*‖coeff C u E c ξ‖ := by
  obtain ⟨ξ,hξ⟩ := flat C hu hs he c
  exact ⟨ξ,scale (by exact_mod_cast card_pos.mpr hn) (Nat.cast_nonneg D.card)
    (norm_nonneg _) hh ht (untwist K hd ha hb hc hξ) hl⟩

end DG.Skew
end FourTerm
