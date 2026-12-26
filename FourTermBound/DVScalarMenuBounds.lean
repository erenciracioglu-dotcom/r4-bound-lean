module

public import FourTermBound.DVScalarMenu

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

open DG
variable {T₀ : QuadSeries n}

lemma law_budget (hb : 100 ≤ b) : 10*b^290 + 10*b^290 + 3*b^289 ≤ rowLevel b := by
  have hp : 1 ≤ b := by linarith only [hb]
  have hl : b^289 ≤ b^290 := pow_le_pow_right₀ hp (by decide)
  have hu : 100*b^290 ≤ rowLevel b := power_room hb (by decide : 290 < 1500)
  linarith only [hl,hu,(Fejer.one_room hb).1]

lemma menu_small (hb : 100 ≤ b) (hs : T₀.Small (b^289)) : Small (menu T₀ b) b := by
  have hp : 1 ≤ b := by linarith only [hb]
  refine ⟨insert_nonempty _ _,menu_count hb hs,?_,?_⟩
  · intro a ha
    obtain h|h := mem_insert.mp ha
    · rw [h]
      change ((0:ℕ):ℝ) ≤ _
      rw [Nat.cast_zero]
      positivity
    obtain ⟨⟨H,v⟩,hx,rfl⟩ := mem_image.mp h
    exact (hs.data H (mem_product.mp hx).1).horiz.trans (pow_le_pow_right₀ hp (by decide))
  intro a ha
  obtain h|h := mem_insert.mp ha
  · subst a
    intro x y s t hs' ht _ _ i
    simp only [emptyPartner,Law.cross]
    simp only [Pi.zero_apply,Int.cast_zero,zero_mul,
      Finset.sum_const_zero,abs_zero]
    positivity
  obtain ⟨⟨H,v⟩,hx,rfl⟩ := mem_image.mp h
  obtain ⟨hH,hv⟩ := mem_product.mp hx
  have hk : ((1:ℕ):ℝ) ≤ 10*b^290 := by
    rw [Nat.cast_one]
    linarith only [(Fejer.one_room hb).1]
  exact (ScalarPartner.projected_low H.F.G v (law_height (hs.data H hH) le_rfl) hk
    (sizes hv)).raise (law_budget hb)

end Offers

end DH
end FourTerm
