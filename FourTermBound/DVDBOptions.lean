module

public import FourTermBound.DVDBContract

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DB
open CZ
open ShiftRoth
set_option exponentiation.threshold 4096
variable {G : Type} [Fintype G] [AddCommGroup G]
variable {Γ Λ : Finset (CharG G)} {a L b r u w K p : ℝ}
variable {A C U P : Finset G} {m n : ℕ}

variable {x y : G}

variable {η R η' : ℝ} {f : G → ℝ}

variable {μ : CZ.Law G} {t c τ : ℝ}

variable {β D E : ℝ}

variable {F : G → ℝ} {V W B : Finset G}

variable {z s : G}

variable {β' q : ℝ} {Q : Finset G}

open ShiftRoth.Pair.Optimize
local notation "av" => ShiftRoth.avg
variable {h d M : ℝ}

variable {ρ κ σ θ : ℝ}

variable {H R' : ℝ}

variable {k : ℕ} {δ : ℝ}

variable {b' v : ℝ}

open ShiftRoth.Pair.Optimize.Levels

variable {g : G → ℝ}

variable {J : Level G}

abbrev Bay (Γ : Finset (CharG G)) (a L H ρ R w r : ℝ) (m : ℕ) :=
  CZ.Window Γ a L H ρ R w r m

def Further (J : Level G) (Γ : Finset (CharG G)) (R a L H ρ : ℝ) :=
  ∀ (Λ : Finset (CharG G)) (s : ℝ), Cell (Γ ∪ Λ) s L H ρ →
    Paid R s (30000*log a) →
    Child (ball (Γ ∪ Λ) s) (signed J.f J.g J.next) 0 (J.amount*exp (J.fee*size Λ))
namespace Bay
variable (Wn : Bay Γ a L H ρ R w r m)
include Wn

lemma option_cell (hJ : J.parent = ball Γ R) (hn : Further J Γ R a L H ρ)
    (hp : Paid R v (30000*log a)) (hv : v ≤ R/H) (hc : Cell (Γ ∪ Λ) v L H ρ) :
    J.Choice (ball (Γ ∪ Λ) v) (size Λ) := by
  refine ⟨size_nonneg _,ball_ne _ hc.pos.le,?_,hn Λ v hc hp⟩
  rw [hJ]
  exact ⟨padded Γ R H,Fine.covers (ball_reduce subset_union_left hv),
    size_mono (Wn.parent.up Wn.span.hp),
    (Wn.parent.ratio Wn.span.hp Wn.span.pos.le).trans (by linarith only [Wn.span.tiny])⟩

lemma inner_cell (hJ : J.parent = ball Γ R) (hn : Further J Γ R a L H ρ) :
    J.Choice (ball Γ w) 0 := by
  have hh : Cell (Γ ∪ ∅) w L H ρ := by
    rw [union_empty]
    exact ⟨Wn.inner.pos,Wn.inner.cap,fun _ => Wn.inner⟩
  simpa only [union_empty,size,card_empty,Nat.cast_zero] using Wn.option_cell hJ hn
    (Wn.cost.relax Wn.inner.pos.le (by linarith only [Wn.span.scale.log_nn])) Wn.mid hh

lemma options (hJ : J.parent = ball Γ R) (hn : Further J Γ R a L H ρ)
    (Λ : Finset (CharG G)) (hv : Paid r v (20000*log a+log m)) :
    ∃ V ⊆ ball (Γ ∪ Λ) v,
      J.Active (ball Γ w) (padded Γ w H) (noise Γ H r).pair (exp (2/H)) V (size Λ) := by
  obtain ⟨u,hu,hs,hc,hp⟩ := Wn.descendant Λ hv
  have ht : u ≤ w/H := hs.trans Wn.down
  exact ⟨ball (Γ ∪ Λ) u,ball_mono _ hu,Wn.option_cell hJ hn hp (ht.trans Wn.inside) hc,
    Fine.covers (ball_reduce subset_union_left ht),
    Wn.span.stable Wn.reg.pos (ball_reduce subset_union_left hs)⟩

lemma usual_cell (hJ : J.parent = ball Γ R) (hn : Further J Γ R a L H ρ) :
    ∃ V, J.Active (ball Γ w) (padded Γ w H) (noise Γ H r).pair (exp (2/H)) V 0 := by
  obtain ⟨V,_,h⟩ := Wn.options hJ hn ∅ Wn.self_paid
  exact ⟨V,by simpa [size] using h⟩
end Bay

structure Permits (J : Level G) (Γ : Finset (CharG G)) (R a L H ρ : ℝ) (m : ℕ) : Prop where
  root : J.parent = ball Γ R
  saving : J.save = ρ
  shift : exp (2/H)^2 * J.next ≤ J.old
  light : 10^9 * J.fee ≤ J.save * J.limit
  peak : 2*J.limit*(m*Levels.increment L) ≤ 1/(100*m)
  cont : Further J Γ R a L H ρ

namespace Bay
variable (Wn : Bay Γ a L H ρ R w r m)
variable (hF : Permits J Γ R a L H ρ m)
variable (hM : (noise Γ H r).pair.mean (missed (ball Γ r)) ≤ ρ)

def build (Wn : Bay Γ a L H ρ R w r m) (hF : Permits J Γ R a L H ρ m)
    (hM : (noise Γ H r).pair.mean (missed (ball Γ r)) ≤ ρ) : Level.Match J where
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
end Bay
end DB
end FourTerm
