module

public import FourTermBound.DVOppositeCharacter
public import FourTermBound.DVCharacterCount

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DI.Sample DN DN.Menu DN.Parts DQ
namespace DH
variable {I J : Box} {m n d k q M N D : ℕ} {b H r c : ℝ}
    {F : Test d k} {A : DI.Item} {P : DI.Sample.Path n m} {S : Progressions m}
    {U : Fin I.n → ℕ} {w : Pt n → ℝ}

variable {f l p : ℕ} {L B : ℝ} {S₀ : DK.Frame k}
    {G : Law d k} {W : Law f k}



open Signal.Selection
variable {K₀ : Vec d →ₗ[ℝ] Vec d} {T : Vec f →ₗ[ℝ] Vec d} {M₀ : DK.Frame f}
  {P : DI.Sample.Path n J.n} {g₀ : Orbit J.n d k} {H₀ : AddSubgroup (Vec k)}


open DK
variable {R : System d f}

namespace Offers
open Catalogue Pairs
variable {s : Finset (ScalarPartner n)}

open ScalarPartner
variable {g : Orbit n A.d A.k}

lemma example_provided (D : DJ.Expansion A.F (b^2)) (hb : 100 ≤ b)
    (h : exp (-b) ≤ carried A g (whole J) w P) :
    provided J b A w (opposites D g) P := by
  refine ⟨pull g P,D,h,fun u hu => ?_⟩
  refine ⟨character A.F.G (-u) g,mem_image_of_mem _
    (mem_insert_of_mem (mem_filter.mp hu).1),?_⟩
  exact ⟨opposite _ _ _ _ (by linarith only [row_large hb,hb])⟩

theorem scalar_direct (hb : 100 ≤ b) (hf : Data A.F b)
    (R₀ : Rule (DI.Sample.Path n J.n))
    (hs : exp (-b) ≤ R₀.prob (carried A g (whole J) w · ≥ exp (-b))) :
    ∃ s : Finset (ScalarPartner n), Small s b ∧
      exp (-(listCost b)) ≤ R₀.prob (provided J b A w s) := by
  let D := Signal.decomposition hb hf
  have hl : b ≤ listCost b := le_self_pow₀ (by linarith only [hb]) (by decide)
  exact ⟨opposites D g,opposite_size D g hb hf,(exp_monotone (neg_le_neg hl)).trans
    (hs.trans (Rule.prob_mono fun _ _ h => example_provided D hb h))⟩

end Offers

end DH
end FourTerm
