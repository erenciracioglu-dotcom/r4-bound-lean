module

public import FourTermBound.DVDBTail
public import FourTermBound.DVDBLower
public import FourTermBound.DVDBFocusMask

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

variable {ι : Type} [Fintype ι] {h : G}

namespace Family
variable (P : Family G ι)

def recovers (f : G → ℝ) (ε p : ℝ) (h : G) :=
  ¬Coupled p ε f h → ∃ X : G → ℝ, P.Approx p h X ∧
    exp (-5*p) ≤ av (fun x => diff f ε h x*X x)

theorem simultaneous (he : 0 ≤ ε) (hs : ε ≤ 1/4) (hp : 1 ≤ p)
    (hf : Capped f (exp p)) (hv : 16*p ≤ v) (hc : P.cost ≤ exp (v/2))
    (hz : ∀ i, versus f ε (P.left i) (P.right i) ≤ exp (-v))
    (hr : Most (exp (-2*p)) (P.recovers f ε p)) :
    Most (exp (-p)) (Coupled p ε f) := by
  apply combine_most hr (P.tail hv hc hz) _ (small_tail hp)
  intro h hh ht
  by_contra hn
  obtain ⟨X,hx,he'⟩ := hh hn
  exact (not_le_of_gt ht) (P.lower he hs hp hf hx he')

end Family

variable {J : Box} {D' : ℕ}

def Usable (D : ℕ) (t ε a v : ℝ) (J : Box) (P : Family (Residue J) ι) :=
  P.cost ≤ exp (v/2) ∧ ∀ i, Focus.Mask D t (DC.price a v) (Focus.height ε v) J (P.left i) ∧
    Capped (P.right i) 1

theorem from_family {F : Residue J → ℝ}
    (he : 0 < ε) (hs : ε ≤ 1/4) (hp : 1 ≤ p)
    (ha : floorPrice ε ≤ a) (hv : 16*p ≤ v)
    (hprice : 4*DC.price a v ≤ DI.Sample.localCost D' t)
    (hf : Capped F (exp p)) (hF : Pass D' t ε J F)
    (P : Family (Residue J) ι) (hu : Usable D' t ε a v J P)
    (hr : Most (exp (-2*p)) (P.recovers F ε p)) :
    Most (exp (-p)) (Coupled p ε F) := by
  refine P.simultaneous he.le hs hp hf hv hu.1 (fun i => ?_) hr
  have hh : Capped F (exp v) := ⟨hf.1,fun x =>
    (hf.2 x).trans (exp_monotone (by linarith only [hp,hv]))⟩
  exact Focus.masked he (by linarith only [hs]) ha (by linarith only [hp,hv]) hprice
    hh hF (hu.2 i).1 (hu.2 i).2
end DB
end FourTerm
