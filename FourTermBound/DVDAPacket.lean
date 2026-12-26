module

public import FourTermBound.DVDAMass
public import FourTermBound.DVTilePulse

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

variable {α : Type} {B : Finset α} {P : α → G × G}
  {h : G × G} {η : α → ℂ} {l : α → G}

def value (C : Pairing G) (f : G → ℂ) (p : G × G) := C.coeff (diff f p.1) p.2

lemma value_cap (C : Pairing G) (hf : ∀ x, ‖f x‖ ≤ 1) (p : G × G) :
    intensity C f p ≤ ‖value C f p‖ := by
  have hu : ‖value C f p‖^2 ≤ 1 := cap C hf p
  change ‖value C f p‖^2 ≤ _
  nlinarith only [hu,norm_nonneg (value C f p)]

def entry (C : Pairing G) (f : G → ℂ) (p : G × G) (x : G) :=
  diff f p.1 x * conj (C.χ p.2 x)

def packet (C : Pairing G) (f : G → ℂ) (B : Finset α) (l : α → G) (P : α → G × G)
    (η : α → ℂ) (x : G) :=
  ∑ v ∈ B, ∑ w ∈ B, η w * entry C f (P w) (x+l v)

lemma entry_mean (C : Pairing G) (f : G → ℂ) (p : G × G) (y : G) :
    cavg univ (fun x => entry C f p (x+y)) = value C f p :=
  congrArg (fun t : ℂ => t / (((univ : Finset G).card:ℝ):ℂ))
    (Equiv.sum_comp (Equiv.addRight y) (entry C f p))

lemma packet_mean (C : Pairing G) (f : G → ℂ) (B : Finset α) (l : α → G)
    (P : α → G × G) (η : α → ℂ) :
    cavg univ (packet C f B l P η) = (B.card:ℂ) * ∑ w ∈ B, η w * value C f (P w) := by
  unfold packet
  rw [interchange]
  simp only [interchange,cavg.mul,entry_mean,sum_const,nsmul_eq_mul]

theorem pick (C : Pairing G) (hf : ∀ x, ‖f x‖ ≤ 1) (l : α → G)
    (he : t*B.card ≤ ∑ w ∈ B, intensity C f (P w)) :
    ∃ η : α → ℂ, (∀ i, ‖η i‖ ≤ 1) ∧
      ∃ x, t*(B.card:ℝ)^2 ≤ ‖packet C f B l P η x‖ := by
  choose η hη hrot using fun w => Tile.optimal (value C f (P w))
  obtain ⟨x,_,hx⟩ := exists_max_image univ (fun x => ‖packet C f B l P η x‖) univ_nonempty
  refine ⟨η,hη,x,?_⟩
  apply le_trans _ (cavg.norm_le univ_nonempty hx)
  apply le_trans _ (Complex.re_le_norm _)
  rw [packet_mean,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,Complex.re_sum]
  simp only [hrot]
  rw [sq,← mul_assoc,mul_comm _ (B.card:ℝ)]
  exact mul_le_mul_of_nonneg_left
    (he.trans (sum_le_sum fun _ _ => value_cap C hf _)) (Nat.cast_nonneg _)

end DG.Derivatives
end FourTerm
