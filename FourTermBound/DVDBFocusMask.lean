module

public import FourTermBound.DVDBFocusBounds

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
open DC
variable {d M : ℝ}

variable {ρ κ σ θ : ℝ}

variable {H R' : ℝ}

variable {k : ℕ} {δ : ℝ}

variable {b' v : ℝ}

open ShiftRoth.Pair.Optimize.Levels

variable {g : G → ℝ}

variable {S : Scheme} {X Y Z : G → ℝ} {ε : ℝ}

namespace Focus

variable {J : Box} {D' : ℕ}

def height (ε v : ℝ) := CZ.factor (2*copiesCount (slack ε))*v

def Mask (D : ℕ) (t p L : ℝ) (J : Box) (X : Residue J → ℝ) :=
  Capped X 1 ∧ ∀ (Γ : Finset (CharG (Residue J))) (K w : ℝ), 0 ≤ K → size Γ ≤ L^3 →
    size Γ*log (2+p+size Γ+8*K) ≤ p → ∀ z : Residue J,
      Probe D t J (fun x => X x*kernel Γ K w (x+z))

lemma mask_compare {F X : Residue J → ℝ}
    (hf : Pass D' t ε J F) (hx : Mask D' t p L J X)
    (hp : 4*p ≤ DI.Sample.localCost D' t) :
    Checks p L (signed (fun x => F x * X x) (fun x => (1+ε)*X x) 1) := by
  intro Γ K w hk hd ht z
  apply (av_congr (g:=fun x => (F x-(1+ε))*(X x*kernel Γ K w (x+z)))
    (fun x => by unfold signed; ring)).le.trans
  apply (hf _ (hx.2 Γ K w hk hd ht z)).trans
  exact (exp_monotone (show -(DI.Sample.localCost D' t/4) ≤ -p by linarith only [hp])).trans
    (le_mul_of_one_le_left (exp_pos _).le (by norm_num))

theorem masked {F X Y : Residue J → ℝ}
    (he : 0 < ε) (hs : ε ≤ 1) (ha : floorPrice ε ≤ a) (hv : 1 ≤ v)
    (hp : 4*DC.price a v ≤ DI.Sample.localCost D' t)
    (hf : Capped F (exp v)) (hF : Pass D' t ε J F)
    (hx : Mask D' t (DC.price a v) (height ε v) J X) (hy : Capped Y 1) :
    versus F ε X Y ≤ exp (-v) := by
  have hh : Capped (fun _ : Residue J => 1+ε) 2 :=
    ⟨fun _ => by positivity,fun _ => by linarith only [hs]⟩
  have hm := Focus.shift_price (show 0 < slack ε by unfold slack; positivity)
    (by unfold slack; linarith only [hs]) ha hv (mask_cap hf hx.1)
    (mask_cap hh hx.1) (Focus.mask_compare hF hx hp) (mask_cap hf hy)
  apply le_trans _ hm
  apply excess_le _ (mask_cap hf hy).1
  intro x
  unfold signed ref
  exact le_of_eq (by ring)
end Focus
end DB
end FourTerm
