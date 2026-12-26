module

public import FourTermBound.DVDBPositive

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
variable {h d M : ℝ}

variable {ρ κ σ θ : ℝ}

variable {H R' : ℝ}

variable {k : ℕ} {δ : ℝ}

variable {b' v : ℝ}

open ShiftRoth.Pair.Optimize.Levels

variable {g : G → ℝ}

variable {S : Scheme} {X Y Z : G → ℝ} {ε : ℝ}

variable {J : Box} {D' : ℕ} {a₁ : ℝ}

def slack (ε : ℝ) := ε/400
def ref (ε : ℝ) := (1+100*slack ε)*(1+ε)
def floorPrice (ε : ℝ) := 10^8*(CZ.factor (2*copiesCount (slack ε)))^5

def Mask (D : ℕ) (t p : ℝ) (J : Box) (X : Residue J → ℝ) :=
  Capped X 1 ∧ ∀ T, Torus p T → Probe D t J (fun x => X x*T x)

def versus (f : G → ℝ) (ε : ℝ) (A B : G → ℝ) :=
  excess (fun x => (f x-ref ε)*A x) (fun x => f x*B x)

lemma mask_cap {I : Type} {f X : I → ℝ} (hf : Capped f b) (hx : Capped X 1) :
    Capped (fun x => f x*X x) b :=
  ⟨fun x => mul_nonneg (hf.1 x) (hx.1 x),fun x =>
    (mul_le_of_le_one_right (hf.1 x) (hx.2 x)).trans (hf.2 x)⟩

lemma mask_compare {F X : Residue J → ℝ}
    (hf : Pass D' t ε J F) (hx : Mask D' t p J X)
    (hp : 4*p ≤ DI.Sample.localCost D' t) :
    DC.Compared p 0 (4*exp (-p))
      (signed (fun x => F x * X x) (fun x => (1+ε)*X x) 1) := by
  intro T hT
  rw [zero_mul,zero_add]
  apply (av_congr (g:=fun x => (F x-(1+ε))*(X x*T x))
    (fun x => by unfold signed; ring)).le.trans
  apply (hf _ (hx.2 T hT)).trans
  exact (exp_monotone (show -(DI.Sample.localCost D' t/4) ≤ -p by linarith only [hp])).trans
    (le_mul_of_one_le_left (exp_pos _).le (by norm_num))

theorem masked {F X Y : Residue J → ℝ}
    (he : 0 < ε) (hs : ε ≤ 1) (ha : floorPrice ε ≤ a) (hv : 1 ≤ v)
    (hp : 4*DC.price a v ≤ DI.Sample.localCost D' t)
    (hf : Capped F (exp v)) (hF : Pass D' t ε J F)
    (hx : Mask D' t (DC.price a v) J X) (hy : Capped Y 1) :
    versus F ε X Y ≤ exp (-v) := by
  have hh : Capped (fun _ : Residue J => 1+ε) 2 :=
    ⟨fun _ => by positivity,fun _ => by linarith only [hs]⟩
  have hm := shift_price (show 0 < slack ε by unfold slack; positivity)
    (by unfold slack; linarith only [hs]) ha hv (mask_cap hf hx.1)
    (mask_cap hh hx.1) (mask_compare hF hx hp) (mask_cap hf hy)
  apply le_trans _ hm
  apply excess_le _ (mask_cap hf hy).1
  intro x
  unfold signed ref
  exact le_of_eq (by ring)
end DB
end FourTerm
