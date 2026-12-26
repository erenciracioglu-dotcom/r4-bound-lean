module

public import FourTermBound.DVDGTwoPairs

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open scoped ComplexConjugate
namespace DG
open Pairing
variable {G : Type} [AddCommGroup G] [Fintype G] {C : Pairing G} {f : G → ℂ}
  {α β : Type} {s q p : Finset α} {t : Finset β} {v : β → α → G}
  {δ μ θ L M N ε η ρ : ℝ}

/-- The eighth power of the usual U³ norm, via the Fourier
fourth moment of each first derivative. -/
def Pairing.cube (C : Pairing G) (f : G → ℂ) :=
  avg univ fun h => ∑ ξ, ‖C.coeff (diff f h) ξ‖^4

omit [Fintype G] in
lemma diff_cap (hf : ∀ x, ‖f x‖ ≤ 1) (h x : G) : ‖diff f h x‖ ≤ 1 := by
  rw [diff,norm_mul,RCLike.norm_conj]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hf _)).trans (hf _)

omit [Fintype G] in
lemma rect_pos (s q : Finset α) (u w : α → G) (f : G → ℂ) (x : G) :
    0 ≤ rectangle s q u w f x :=
  avg.nonneg fun _ _ => avg.nonneg fun _ _ => norm_nonneg _

omit [Fintype G] in
lemma rect_cap (hs : s.Nonempty) (hq : q.Nonempty) (hf : ∀ x, ‖f x‖ ≤ 1)
    (u w : α → G) (x : G) : rectangle s q u w f x ≤ 1 :=
  avg.bound hq fun _ _ => avg.bound hq fun _ _ =>
    cavg.norm_le hs fun _ _ => diff_cap hf _ _

def pairMean (s q : Finset α) (t : Finset β) (v : β → α → G) (f : G → ℂ) :=
  avg t fun z => avg t fun w => avg univ (rectangle s q (v z) (v w) f)

lemma pairMean.pos (s q : Finset α) (t : Finset β) (v : β → α → G) (f : G → ℂ) :
    0 ≤ pairMean s q t v f :=
  avg.nonneg fun _ _ => avg.nonneg fun _ _ => avg.nonneg fun _ _ => rect_pos _ _ _ _ _ _

lemma pairMean.cap (hs : s.Nonempty) (hq : q.Nonempty) (ht : t.Nonempty)
    (v : β → α → G) (hf : ∀ x, ‖f x‖ ≤ 1) : pairMean s q t v f ≤ 1 :=
  avg.bound ht fun _ _ => avg.bound ht fun _ _ =>
    avg.bound univ_nonempty fun _ _ => rect_cap hs hq hf _ _ _

lemma pairMean.flat (C : Pairing G) (hs : s.Nonempty) (hq : q.Nonempty) (ht : t.Nonempty)
    (ha : Spread s t v δ L) (hb : Spread q t v μ M)
    (hε : 0 < ε) (hδ : 0 ≤ δ) (hμ : 0 ≤ μ) (hη : 0 ≤ η) (he : δ+ε*L ≤ η^2)
    (hf : ∀ x, ‖f x‖ ≤ 1) :
    pairMean s q t v f ≤ μ + M*η + (∑ ξ, ‖C.coeff f ξ‖^4) * (ε^4)⁻¹ := by
  by_cases h : C.Flat f ε
  · have hp : power f ≤ 1 := avg.bound univ_nonempty fun _ _ =>
      pow_le_one₀ (norm_nonneg _) (hf _)
    apply (two_pairs hs ht ha hb hε.le hδ h hp hη he).trans
    exact le_add_of_nonneg_right (by positivity)
  apply (cap hs hq ht v hf).trans
  apply le_add_of_nonneg_of_le (add_nonneg hμ (mul_nonneg hb.positive hη))
  unfold Pairing.Flat at h
  push Not at h
  obtain ⟨ξ,hξ⟩ := h
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),one_mul]
  exact (pow_le_pow_left₀ hε.le hξ.le 4).trans
    (single_le_sum (f:=fun ξ => ‖C.coeff f ξ‖^4) (fun _ _ => by positivity) (mem_univ ξ))

end DG
end FourTerm
