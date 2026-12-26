module

public import FourTermBound.DVDCPriceBounds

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

open Grid
variable {u v U φ : Residue J → ℝ} {χ : Residue J → ℂ} {p R A : ℝ}

variable {w : ℝ}

/-- The instance of CZ (4) needed on the side residue groups. -/
def LinearInput (D : ℕ) (A H ε : ℝ) : Prop :=
  ∀ {J : Box} {N : ℕ}, Sides J N → (∀ i, D ≤ J.H i) →
    ∀ t : ℝ, 0 < t → t ≤ 1 →
    Smooth (Residue J) H ε (depth H (DC.length t)) (fee A H t)

/-- The simultaneous DB comparison with the reference equal to 1+ε.
The hypothesis on the tests is stated directly on the pulled-back group
orbits of the size available in DI, including the space for the masks. -/
def PairInput (D : ℕ) (A H ε : ℝ) : Prop :=
  ∀ {J : Box} {N : ℕ}, Sides J N → (∀ i, D ≤ J.H i) →
    ∀ t : ℝ, 0 < t → t ≤ 1 →
    ∀ g : Residue J → ℝ, Capped g (exp (DC.length t)) → Pass D t ε J g →
      Most (exp (-fee A H t)) (Coupled (fee A H t) ε g)

structure Funding (D : ℕ) (c A H ε : ℝ) : Prop where
  large : 100 ≤ D
  scale : 10^150 ≤ H
  fee : 4 ≤ A
  high : charge A H ≤ D
  positive : 0 ≤ c
  gain : 8*c ≤ ε
  slack : ε ≤ 1/4

lemma Input.initial (h : Input D J N t f) (hh : Enough D A H t) :
    exp (-(localCost D t/4)) ≤ avg J.sites f :=
  (exp_monotone (by linarith only [hh.cost,hh.length] :
    -(localCost D t/4) ≤ -DC.length t)).trans (length_mean h.pos h.dense)

theorem recover (h : Funding D c A H ε) (hz : LinearInput D A H ε)
    (hb : PairInput D A H ε) : Recovery D c H := by
  intro J N t f hi g hg hf
  by_contra hn
  have hu : 2 ≤ H := le_trans (by norm_num) h.scale
  have hp := enough hu h.fee h.large h.high t
  have hc := hi.cap hg
  have hs := passes hg hn (hi.initial hp) h.gain h.positive
  exact hf ((hz hi.sides hi.large t hi.pos hi.small).stable hu (length_large t)
    (by linarith only [h.gain,h.positive]) h.slack hp.power hc
    (hs.horizontal hp.price_low hp.horizontal hp.central hp.cost)
    (hb hi.sides hi.large t hi.pos hi.small g hc hs))

theorem absolute (h : Funding D c A H ε) (hz : LinearInput D A H ε)
    (hb : PairInput D A H ε) : Absolute D c :=
  Recovery.absolute h.large h.scale (recover h hz hb)

end DC
end FourTerm
