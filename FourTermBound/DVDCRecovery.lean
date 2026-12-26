module

public import FourTermBound.DVDCFailure
public import FourTermBound.DVSmallInverse

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DC
open DG DI.Sample
variable {I J : Box} {N q : ℕ} {c t ε : ℝ} {f : Pt J.n → ℝ}

variable {x y z : Residue J} {a b : ℕ} {μ : Residue J → ℝ}

variable {H L : ℝ}

open DI DI.Cover
variable {D : ℕ} {g : Residue J → ℝ}

def Profit (D : ℕ) (c : ℝ) (J : Box) (t : ℝ) (f : Pt J.n → ℝ) : Prop :=
  ∃ A : Item, A.allowed D (localCost D t) t ∧
    scored A J.sites (fun y => f y-(1+8*c)*avg J.sites f) (exp (-(localCost D t/2)))

structure Input (D : ℕ) (J : Box) (N : ℕ) (t : ℝ) (f : Pt J.n → ℝ) : Prop where
  sides : Sides J N
  large : ∀ j, D ≤ J.H j
  pos : 0 < t
  small : t ≤ 1
  bounds : ∀ x ∈ J.sites, 0 ≤ f x ∧ f x ≤ 1
  dense : t/4 ≤ avg J.sites f

lemma Input.cap (h : Input D J N t f) (hg : Family (scaled J f) g) :
    Capped g (exp (DC.length t)) :=
  hg.cap (length_large t) (normalization h.bounds (length_mean h.pos h.dense))

/-- No sparsity or progression hypothesis enters the remaining estimate. -/
def Recovery (D : ℕ) (c H : ℝ) : Prop :=
  ∀ {J N t f}, Input D J N t f →
    ∀ g, Family (scaled J f) g → ¬ Stable H (DC.length t) g → Profit D c J t f

theorem Recovery.absolute (hD : 100 ≤ D) (hh : 10^150 ≤ H) (h : Recovery D c H) :
    Absolute D c := by
  intro J N hj hs t ht ht' f hf ha
  obtain ⟨g,hg,hb⟩ := failure hj (fun i => hD.trans (hs i)) hf
    (length_mean ht ha) (length_large t) hh
  exact h ⟨hj,hs,ht,ht',hf.bounds,ha⟩ g hg hb

end DC
end FourTerm
