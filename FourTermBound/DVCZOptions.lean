module

public import FourTermBound.DVCZShrink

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

def Continuation (J : Step G) (Γ : Finset (CharG G)) (R a L H ρ : ℝ) :=
  ∀ (Λ : Finset (CharG G)) (s : ℝ), Cell (Γ ∪ Λ) s L H ρ →
    Paid R s (30000*log a) →
    Child (ball (Γ ∪ Λ) s) J.f J.next (J.amount*exp (J.fee*size Λ))

def noise (Γ : Finset (CharG G)) (H r : ℝ) := sample Γ (H^2/r) (r-r/H)

namespace Window
variable (Wn : Window Γ a L H ρ R w r m)
include Wn

lemma option_cell (hJ : J.parent = ball Γ R) (hn : Continuation J Γ R a L H ρ)
    (hp : Paid R v (30000*log a)) (hv : v ≤ R/H) (hc : Cell (Γ ∪ Λ) v L H ρ) :
    J.Choice (ball (Γ ∪ Λ) v) (size Λ) := by
  refine ⟨size_nonneg _,ball_ne _ hc.pos.le,?_,hn Λ v hc hp⟩
  rw [hJ]
  exact ⟨padded Γ R H,Fine.covers (ball_reduce subset_union_left hv),
    size_mono (Wn.parent.up Wn.span.hp),
    (Wn.parent.ratio Wn.span.hp Wn.span.pos.le).trans (by linarith only [Wn.span.tiny])⟩

lemma inner_cell (hJ : J.parent = ball Γ R) (hn : Continuation J Γ R a L H ρ) :
    J.Choice (ball Γ w) 0 := by
  have hh : Cell (Γ ∪ ∅) w L H ρ := by
    rw [union_empty]
    exact ⟨Wn.inner.pos,Wn.inner.cap,fun _ => Wn.inner⟩
  simpa only [union_empty,size,card_empty,Nat.cast_zero] using Wn.option_cell hJ hn
    (Wn.cost.relax Wn.inner.pos.le (by linarith only [Wn.span.scale.log_nn])) Wn.mid hh

lemma options (hJ : J.parent = ball Γ R) (hn : Continuation J Γ R a L H ρ)
    (Λ : Finset (CharG G)) (hv : Paid r v (20000*log a+log m)) :
    ∃ V ⊆ ball (Γ ∪ Λ) v,
      J.Active (ball Γ w) (padded Γ w H) (noise Γ H r).pair (exp (2/H)) V (size Λ) := by
  obtain ⟨u,hu,hs,hc,hp⟩ := Wn.descendant Λ hv
  have ht : u ≤ w/H := hs.trans Wn.down
  exact ⟨ball (Γ ∪ Λ) u,ball_mono _ hu,Wn.option_cell hJ hn hp (ht.trans Wn.inside) hc,
    Fine.covers (ball_reduce subset_union_left ht),
    Wn.span.stable Wn.reg.pos (ball_reduce subset_union_left hs)⟩

lemma usual_cell (hJ : J.parent = ball Γ R) (hn : Continuation J Γ R a L H ρ) :
    ∃ V, J.Active (ball Γ w) (padded Γ w H) (noise Γ H r).pair (exp (2/H)) V 0 := by
  obtain ⟨V,_,h⟩ := Wn.options hJ hn ∅ Wn.self_paid
  exact ⟨V,by simpa [size] using h⟩
end Window

end CZ
end FourTerm
