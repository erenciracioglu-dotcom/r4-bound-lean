module

public import FourTermBound.DVEncodeRows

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

namespace Pairs
variable {Q : Pairs n d k f}

open Catalogue
variable {Q : Pairs n A.d A.k f} {R₀ : Rule (DI.Sample.Path n J.n)}

lemma freeze_spaces (hl : 1 ≤ L) (hc : L ≤ B) (hh : price A.d f A.k L + L < B)
    (hp : exp (-L) ≤ R₀.prob (flexible J b L A w Q)) :
    ∃ Q' : Pairs n A.d A.k f, Q'.Valid A.F.G B ∧ exp (-B) ≤ R₀.prob (paired J b B A w Q') := by
  have ha : ((Q.admissible A.F.G L).card:ℝ) ≤ exp (price A.d f A.k L) :=
    le_trans (Nat.cast_le.mpr (card_filter_le _ _)) (book_card A.d f A.k hl)
  have hm : ((Q.admissible A.F.G L).card:ℝ)*exp (-B) < R₀.prob (flexible J b L A w Q) := by
    apply lt_of_lt_of_le _ hp
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right ha (exp_pos _).le)
    rw [← exp_add,exp_lt_exp]
    linarith only [hh]
  obtain ⟨C,hC,hq⟩ := Rule.pigeonhole (fun C => paired J b L A w (Q.encoded C))
    (fun _ _ h => flexible.encode h) hm
  exact ⟨Q.encoded C,(mem_filter.mp hC).2.increase hc,
    hq.le.trans (Rule.prob_mono fun _ _ h => h.increase hc)⟩

def rowLevel (b : ℝ) := b^1500

lemma add_slack {x y u v z : ℝ} (hx : x ≤ 12*u) (hy : y ≤ u) (hv : 10000*v ≤ z)
    (hu : 1 ≤ u) (he : 1*u ≤ v) : x+y < z := by
  linarith only [hx,hy,hv,hu,he]

lemma price_aux (hb : 100 ≤ b) (hd : (d:ℝ) ≤ b)
    (hk : (k:ℝ) ≤ b) (hf : (f:ℝ) ≤ b^320) :
    Catalogue.price d f k (rowLevel b) ≤ 12*b^2141 := by
  have hh : 1 ≤ b := by linarith only [hb]
  have h₁ : b ≤ b^320 := le_self_pow₀ hh (by decide)
  have h₂ : 0 ≤ rowLevel b := by unfold rowLevel; positivity
  show Catalogue.price d f k (rowLevel b) ≤ 12*b^2141
  exact (by
    unfold Catalogue.price
    calc
      _ ≤ b*(2*b^320)^2*(3*rowLevel b) := by
        gcongr
        linarith only [hd,hf,h₁]
      _ = _ := by unfold rowLevel; ring)

lemma general_price {x : ℝ} {i j t : ℕ} (hb : 100 ≤ b) (ht : x ≤ 12*b^i)
    (h₁ : t ≤ i) (h₂ : i+3 ≤ j) : x+b^t < b^j := by
  have hh : 1 ≤ b := by linarith only [hb]
  have hm : b^t ≤ b^i := pow_le_pow_right₀ hh h₁
  have hu := factor_cost hb h₂
  have hn : 1 ≤ b^i := one_le_pow₀ hh
  have hv : 1*(b^i) ≤ b*(b^i) := mul_le_mul_of_nonneg_right hh (zero_le_one.trans hn)
  exact add_slack ht hm hu hn hv

attribute [local irreducible] npowRec in
lemma price_bound (hb : 100 ≤ b) (hd : (d:ℝ) ≤ b)
    (hk : (k:ℝ) ≤ b) (hf : (f:ℝ) ≤ b^320) :
    Catalogue.price d f k (rowLevel b) + rowLevel b < pairCost b :=
  by
    unfold pairCost rowLevel
    refine @general_price b (Catalogue.price d f k (b^1500)) 2141 2200 1500 hb ?_ ?_ ?_
    · exact price_aux hb hd hk hf
    · decide
    · decide

end Pairs

end DH
end FourTerm
