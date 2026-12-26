module

public import FourTermBound.DVDGPadded
public import FourTermBound.DVUniformDerivative

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DI.Sample
namespace DG
variable {n m p d N D k u l : ℕ} {I J : Box} {b R : ℝ}


variable {z w y : Pair} {s : Finset Pair}

variable {U : Fin I.n → ℕ} {i : Fin I.n} {x x' : Pt I.n}

lemma pad_card (I : Box) : Fintype.card (Padded I) = 4^I.n * I.sites.card := by
  rw [padded_card,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,I.card]

lemma root_bound (I : Box) (a : Padded I → ℝ) (ha : ∀ x, 0 ≤ a x) (y : Pt I.n) :
    avg I.sites (fun x => a (pad I (x+y))) ≤ (4:ℝ)^I.n * avg univ a := by
  have ht : Set.InjOn (pad I) (I.sites:Set (Pt I.n)) := fun _ hx _ hy => pad_inj hx hy
  rw [← avg_translate a (pad I y),avg,avg,card_univ,pad_card,Nat.cast_mul,
    Nat.cast_pow,Nat.cast_ofNat,← mul_div_assoc,mul_div_mul_left _ _ (by positivity : (4:ℝ)^I.n ≠ 0)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (subset_univ (I.sites.image (pad I))) (fun x _ _ => ha (x+pad I y)))
  rw [sum_image ht]
  exact le_of_eq (sum_congr rfl fun _ _ => by rw [map_add])

end DG
end FourTerm
