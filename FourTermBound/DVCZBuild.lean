module

public import FourTermBound.DVCZVarianceFee

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace CZ
open ShiftRoth
set_option exponentiation.threshold 4096
variable {G : Type} [Fintype G] [AddCommGroup G]
variable {Γ Λ : Finset (CharG G)} {a L b r u w K p : ℝ}
variable {A C U P : Finset G} {m n : ℕ}

variable {x y : G}

variable {η R η' : ℝ} {f : G → ℝ}

variable {μ : Law G} {t c τ : ℝ}

variable {β D E : ℝ}

variable {F : G → ℝ} {V W B : Finset G}

variable {z s : G}

variable {β' q : ℝ} {Q : Finset G}

open ShiftRoth.Pair ShiftRoth.Pair.Optimize
local notation "av" => ShiftRoth.avg
variable {h d M : ℝ}

variable {ρ κ σ θ : ℝ}

variable {H R' : ℝ}

variable {k : ℕ} {δ : ℝ}

variable {b' v : ℝ} {J : Step G}

open ShiftRoth.Pair.Optimize.Levels

structure Fit (J : Step G) (Γ : Finset (CharG G)) (R a L H ρ : ℝ) (m : ℕ) : Prop where
  root : J.parent = ball Γ R
  saving : J.save = ρ
  shift : exp (2/H)^2 * J.next ≤ J.old
  light : 10^9 * J.fee ≤ J.save * J.limit
  peak : 2*J.limit*(m*Levels.increment L) ≤ 1/(100*m)
  cont : Continuation J Γ R a L H ρ

namespace Window
variable (Wn : Window Γ a L H ρ R w r m)
variable (hF : Fit J Γ R a L H ρ m)
variable (hM : (noise Γ H r).pair.mean (missed (ball Γ r)) ≤ ρ)

def build (Wn : Window Γ a L H ρ R w r m) (hF : Fit J Γ R a L H ρ m)
    (hM : (noise Γ H r).pair.mean (missed (ball Γ r)) ≤ ρ) : Step.Match J where
  pad := padded Γ R H
  inner := ball Γ w
  larger := padded Γ w H
  law := (noise Γ H r).pair
  q := exp (2/H)
  m := m
  picked := Wn.inner_cell hF.root hF.cont
  cover := by rw [hF.root]; exact Fine.covers (ball_mono _ Wn.mid)
  large := by rw [hF.root]; exact size_mono (Wn.parent.up Wn.span.hp)
  outerCost := by rw [hF.root,hF.saving]; exact Wn.parent.ratio Wn.span.hp Wn.span.pos.le
  bigger := size_mono (Wn.inner.up Wn.span.hp)
  innerCost := by rw [hF.saving]; exact Wn.inner.ratio Wn.span.hp Wn.span.pos.le
  overlap := by
    rw [hF.saving]
    exact Wn.inner.overlap_bound Wn.span.hp Wn.span.pos.le
      (by linarith only [Wn.span.tiny]) Wn.small hM
  nonneg := (exp_pos _).le
  shiftCost := by rw [hF.saving]; exact Wn.span.exp_fee
  shift := hF.shift
  copies := Wn.span.copies
  variance := Wn.span.variance_pad Wn.inner
  enough := by rw [hF.saving]; exact Wn.span.copies_fee
  light := hF.light
  standard := Wn.usual_cell hF.root hF.cont

include Wn hF hM

lemma gain (h : Gain A (size (ball Γ w)) L m Γ r (20000*log a + log m)) :
    (Wn.build hF hM).Improved A := by
  obtain ⟨s,hs,_,Λ,v,_,hd,hv,hl⟩ := h
  obtain ⟨V,hV,ho⟩ := Wn.options hF.root hF.cont Λ hv
  refine ⟨V,size Λ,s,ho,hl V hV ho.choice.live,?_⟩
  have hg := mul_le_mul_of_nonneg_left hd J.base
  have he := mul_le_mul_of_nonneg_right hF.peak (show 0 ≤ s by linarith only [hs])
  change 2*(J.limit*size Λ) ≤ s/(100*m)
  rw [div_eq_mul_inv] at he ⊢
  linarith only [hg,he]
end Window

end CZ
end FourTerm
