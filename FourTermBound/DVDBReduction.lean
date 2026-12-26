module

public import FourTermBound.DVDBTogether
public import FourTermBound.DVDCInputs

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

variable {J : Box} {D' : ℕ} {N : ℕ}
open DI.Sample DG

/-- A sufficient finite approximation statement. Its hypothesis on F
uses only the pointwise cap. No upper bounds against test functions
are used in constructing the family. -/
def Families (D : ℕ) (t ε p : ℝ) (J : Box) (F : Residue J → ℝ) :=
  ∃ a v : ℝ, floorPrice ε ≤ a ∧ 16*p ≤ v ∧ 4*DC.price a v ≤ localCost D t ∧
    ∃ (ι : Type) (_ : Fintype ι) (P : Family (Residue J) ι),
      Usable D t ε a v J P ∧ Most (exp (-2*p)) (P.recovers F ε p)

theorem pair_input (hh : 2 ≤ H) (ha : 4 ≤ a)
    (hd : 100 ≤ D') (hc : DC.charge a H ≤ D')
    (he : 0 < ε) (hs : ε ≤ 1/4)
    (h : ∀ {J : Box} {N : ℕ}, Sides J N → (∀ i, D' ≤ J.H i) →
      ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ F : Residue J → ℝ, Capped F (exp (DC.length t)) →
        Families D' t ε (DC.fee a H t) J F) : DC.PairInput D' a H ε := by
  intro J N hj hi t ht hs' F hf hF
  obtain ⟨b,v,hb,hv,hp,ι,hι,P,hu,hr⟩ := h hj hi t ht hs' F hf
  have h₀ := DC.enough hh ha hd hc t
  exact from_family he hs (by linarith only [h₀.price_low]) hb hv hp
    ⟨hf.1,fun x => (hf.2 x).trans (exp_monotone h₀.length)⟩ hF P hu hr
end DB
end FourTerm
