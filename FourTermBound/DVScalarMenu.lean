module

public import FourTermBound.DVCharacterLaw
public import FourTermBound.DVQuadraticRoom
public import FourTermBound.DVOneExpansion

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

def emptyPartner (n : ℕ) : ScalarPartner n :=
  ⟨0,⟨0,by simp⟩,0,0,pure_zero⟩

def menu (T₀ : QuadSeries n) (b : ℝ) :=
  insert (emptyPartner n)
    ((T₀.terms ×ˢ vectors 1 (10*b^290)).image fun p =>
      ScalarPartner.character p.1.F.G p.2 p.1.g)

lemma in_menu {H : DG.Term n} {v : Pt 1} (hH : H ∈ T₀.terms)
    (hv : smallRow v (exp (10*b^290))) :
    ScalarPartner.character H.F.G v H.g ∈ menu T₀ b :=
  mem_insert_of_mem (mem_image.mpr ⟨(H,v),mem_product.mpr ⟨hH,vectors_mem hv⟩,rfl⟩)

lemma sizes {v : Pt k} (h : v ∈ vectors k L) : smallRow v (exp L) := by
  intro i
  have he := in_band.mp (tuples_mem.mp h i)
  apply le_trans _ (Nat.floor_le (exp_pos L).le)
  exact_mod_cast he

lemma menu_cost (hb : 100 ≤ b) : exp (b^289+1*(3*(10*b^290)))+1 ≤ exp (b^305) := by
  have hl : 1 ≤ b := by linarith only [hb]
  have hr : b^289 ≤ b^290 := pow_le_pow_right₀ hl (by decide)
  have he : b ≤ b^290 := le_self_pow₀ hl (by decide)
  let M := b^289+1*(3*(10*b^290))
  have ht : M+1 ≤ b^305 := by
    unfold M
    linarith only [power_room hb (by decide : 290 < 305),hr,he,hb]
  apply le_trans _ (exp_monotone ht)
  rw [exp_add M]
  have hm : 0 ≤ M := by unfold M; positivity
  change exp M+1 ≤ _
  linarith only [one_le_exp hm,mul_le_mul_of_nonneg_left (add_one_le_exp 1) (exp_pos M).le]

lemma menu_count (hb : 100 ≤ b) (hs : T₀.Small (b^289)) :
    ((menu T₀ b).card:ℝ) ≤ exp (b^305) := by
  have hh : 1 ≤ 10*b^290 := by linarith only [(Fejer.one_room hb).1]
  apply le_trans (Nat.cast_le.mpr ((card_insert_le _ _).trans
    (Nat.add_le_add_right card_image_le 1)))
  rw [Nat.cast_add,Nat.cast_one,card_product,Nat.cast_mul]
  apply le_trans _ (menu_cost hb)
  rw [exp_add]
  have hmul := mul_le_mul hs.size (vectors_card 1 hh) (Nat.cast_nonneg _) (exp_pos _).le
  rw [Nat.cast_one] at hmul
  linarith only [hmul]

end Offers

end DH
end FourTerm
