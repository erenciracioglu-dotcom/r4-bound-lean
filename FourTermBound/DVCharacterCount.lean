module

public import FourTermBound.DVCharacterLaw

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
variable (D : DJ.Expansion F (b^2)) (g : Orbit n d k)

def opposites := (insert 0 D.rows).image (fun u => character F.G (-u) g)

lemma pair_bound (hb : 100 ≤ b) : exp (b^12) + 1 ≤ exp (b^305) := by
  have hh : 1 ≤ b := by linarith only [hb]
  have he : b^12+1 ≤ b^305 := by
    have hm := factor_cost (i:=12) (j:=305) hb (by decide)
    have hl : 1 ≤ b^12 := one_le_pow₀ hh
    have hv := le_mul_of_one_le_left (zero_le_one.trans hl) hh
    linarith only [hm,hv,hl]
  apply le_trans _ (exp_monotone he)
  rw [exp_add]
  have ht := mul_le_mul_of_nonneg_left (add_one_le_exp 1) (exp_pos (b^12)).le
  linarith only [ht,add_one_le_exp (b^12),show 0 ≤ b^12 by positivity]

lemma opposite_size (hb : 100 ≤ b) (hf : Data F b) : Small (opposites D g) b := by
  have hp : 1 ≤ b := by linarith only [hb]
  have hc : b^10 + b^10 + 3*b ≤ rowLevel b := by
    have he : 10000*(b*b^10) ≤ rowLevel b := factor_cost (i:=10) (j:=1500) hb (by decide)
    have hl : b ≤ b^10 := le_self_pow₀ hp (by decide)
    have hm := le_mul_of_one_le_left (show 0 ≤ b^10 by positivity) hp
    linarith only [he,hl,hm,hb]
  refine ⟨(insert_nonempty _ _).image _,?_,?_,?_⟩
  · apply le_trans (Nat.cast_le.mpr (card_image_le.trans (card_insert_le _ _)))
    rw [Nat.cast_add,Nat.cast_one]
    apply le_trans _ (pair_bound hb)
    have hh := D.count
    rw [← pow_mul] at hh
    exact add_le_add_left hh _
  · intro a ha
    obtain ⟨u,_,rfl⟩ := mem_image.mp ha
    exact hf.horiz.trans (le_self_pow₀ hp (by decide))
  intro a ha
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
  have hs : smallRow (-u) (exp (b^10)) := by
    obtain h | h := mem_insert.mp hu
    · subst u
      intro i
      simp [(exp_pos _).le]
    have hm := (D.modes u h).small
    rw [← pow_mul] at hm
    exact fun i => by simpa only [Pi.neg_apply,Int.cast_neg,abs_neg] using hm i
  exact (projected_low _ _ (law_height hf le_rfl)
    (hf.central.trans (le_self_pow₀ hp (by decide))) hs).raise hc

end Offers

end DH
end FourTerm
