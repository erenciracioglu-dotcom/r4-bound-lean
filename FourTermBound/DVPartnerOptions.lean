module

public import FourTermBound.DVCombinePartners
public import FourTermBound.DVFrameCatalogue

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

structure Small (s : Finset (ScalarPartner n)) (b : ℝ) : Prop where
  present : s.Nonempty
  count : (s.card:ℝ) ≤ exp (b^305)
  size : ∀ a ∈ s, (a.d:ℝ) ≤ b^300
  law : ∀ a ∈ s, LowLaw a.W (rowLevel b)

def options (d k : ℕ) (s : Finset (ScalarPartner n)) (b : ℝ) : Finset (Partners n d k) :=
  (frames k (b^10) ×ˢ tuples k s).image (fun p => ⟨Bundle.total p.2,Bundle.group p.2 p.1⟩)

lemma option_price (hb : 100 ≤ b) (hk : (k:ℝ) ≤ b) :
    frameCost k (b^10) + k*b^305 ≤ listCost b := by
  have hl : 1 ≤ b := by linarith only [hb]
  have hw : frameCost k (b^10) + k*b^305 ≤ 3*b^12 + b + b^306 := by
    unfold frameCost
    calc
      _ ≤ b*(b*(3*b^10))+b*1 + b*b^305 := by gcongr
      _ = _ := by ring
  have hh : b^12 ≤ b^306 := pow_le_pow_right₀ hl (by decide)
  have he : b ≤ b^306 := le_self_pow₀ hl (by decide)
  have hu : 10000*(b*b^306) ≤ listCost b := factor_cost (i:=306) (j:=1000) hb (by decide)
  have hz := le_mul_of_one_le_left (show 0 ≤ b^306 by positivity) hl
  linarith only [hw,hh,he,hu,hz,hb]

lemma Small.option_count (h : Small s b) (d : ℕ) (hb : 100 ≤ b) (hk : (k:ℝ) ≤ b) :
    ((options d k s b).card:ℝ) ≤ exp (listCost b) := by
  apply le_trans (Nat.cast_le.mpr card_image_le)
  rw [card_product,Nat.cast_mul]
  apply le_trans _ (exp_monotone (option_price hb hk))
  rw [exp_add]
  exact mul_le_mul (frame_count k (one_le_pow₀ (by linarith only [hb])))
    (tuples_card k h.count) (Nat.cast_nonneg _) (exp_pos _).le

lemma Small.size_bound (h : Small s b) (d : ℕ) (hb : 100 ≤ b) (hk : (k:ℝ) ≤ b) :
    ∀ Q ∈ options d k s b, (Q.1:ℝ) ≤ b^320 := by
  intro Q hQ
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hQ
  have hh := tuples_mem.mp (mem_product.mp hp).2
  apply (Bundle.dimension p.2 (fun i => h.size _ (hh i))).trans
  apply (mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ b^300)).trans
  rw [← pow_succ']
  exact pow_le_pow_right₀ (by linarith only [hb]) (by decide)

end Offers

end DH
end FourTerm
