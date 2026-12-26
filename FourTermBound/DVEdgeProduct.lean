module

public import FourTermBound.DVEdgeCube

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Cubes
namespace Count
open DM
variable {n a L : ℕ} {I : Box} {b : ℝ}

variable {V : Progressions n}
open scoped ComplexConjugate

lemma average_product {α β : Type} (s : Finset α) (t : Finset β) (g : α → ℂ) (f : β → ℂ) :
    cavg (s ×ˢ t) (fun x => g x.1*f x.2) = cavg s g * cavg t f := by
  simp only [cavg,sum_product,← mul_sum,← sum_mul,card_product,Nat.cast_mul,
    Complex.ofReal_mul,div_mul_div_comm]

lemma edge_P (V : Progressions n) (g : Face 1 → Pt n → ℂ) :
    cavg (cubes 1 V) (fun X => ∏ s, g s (point (rows X) s)) =
      cavg V.support (g ∅) * cavg V.support (g {0}) := by
  rw [← average_product,edge_image,cavg,sum_image edge_inj.injOn,
    card_image_of_injective _ edge_inj]
  simp only [prod_edge,edge_left,edge_right,cavg]

lemma edge_product (V : Progressions n) (g : Pt n → ℂ) :
    cavg (cubes 1 V) (fun X => ∏ s : Face 1,
      ((if s = ∅ then g else fun x => conj (g x)) (point (rows X) s))) =
      (↑(‖cavg V.support g‖^2:ℝ):ℂ) := by
  rw [edge_P V (fun s => if s = ∅ then g else fun x => conj (g x))]
  simp only [ite_true,ite_eq_right (show ({0} : Face 1) ≠ ∅ from singleton_ne_empty _),
    cavg.star,Complex.mul_conj,Complex.normSq_eq_norm_sq]

end Count
end Cubes
end FourTerm
