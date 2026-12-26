module

public import FourTermBound.DVScorePanel
public import FourTermBound.DVReadFactors

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DN
variable {p d C : ℕ} {w t c δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

variable {n a l m : ℕ} {b : ℝ}

open DT

variable {A : Chart p w U}

open MeasureTheory CX
variable {q : ℕ}

open DS


open LiftLaw
namespace Segment
variable (J : Segment A b) (R : Drawn A) (h : RealSize p A.a)

variable (Z : Window A) (L : Right Z) (hg : R.Good) (x : Pt I.n)
    (u : Pt A.small.n) (v : Pt A.large.n) (r : Pt A.longs)
    (F : Reading (R.modular Z L hg))


variable (G : Factors Z.outputs)

def factorPanel := flatten R Z L hg (G.read (R.modular Z L hg)) x

lemma factor_unit : UnitPanel (factorPanel R Z L hg x G) := by
  let M := R.modular Z L hg
  constructor
  · intro u v r t ht
    funext e y
    exact DQ.response_mod _ _ M.pos M.depth (M.D.horiz_mod u v ht) (M.D.central_mod u v ht)
  · intro u v r
    exact (G.cont M x r u v (R.R.frame.unscaled.cont_solve (normalized I x))).measurable
  intro u v r e t
  exact (DQ.response_test _ _ M.pos M.depth).1 _ _

def result (a₁ : Pt I.n → ℝ) :=
  (R.model Z).score Z.intervals (R.modular Z L hg) A.big h a₁ (G.read (R.modular Z L hg))

lemma factor_result (a₁ : Pt I.n → ℝ) :
    result R h Z L hg G a₁ =
      (source Z).readMean R h a₁ (fun x => factorPanel R Z L hg x G) :=
  original_score R h Z L hg _ a₁ fun x _ => (factor_unit R Z L hg x G).reg

def belowFactor (a₁ c : Pt I.n → ℝ) :=
  ∀ x ∈ I.sites, ∀ u v r s e t, J.contains u v r s e t →
    c x ≤ 1 + a₁ x * G.read (R.modular Z L hg) x s e t r u v

theorem packed_factor {β : Type} (s : Finset β) (V : β → Segment A b)
    (c : β → Pt I.n → ℝ) (a₁ : Pt I.n → ℝ)
    (hb : B p ≤ b) (hp : (source Z).Packing s V)
    (hn : ∀ i ∈ s, ∀ x ∈ I.sites, 0 ≤ c i x)
    (ha : ∀ x ∈ I.sites, |a₁ x| ≤ 1)
    (hl : ∀ i ∈ s, (V i).belowFactor R Z L hg G a₁ (c i)) :
    ∑ i ∈ s, (V i).V.support.card * (V i).scalarMean R h (c i) ≤
      Z.V.support.card * ((source Z).scalarMean R h (fun _ => 1) + result R h Z L hg G a₁) := by
  rw [factor_result]
  apply (source Z).packed_read R h s V c a₁ hb hp hn
    (fun x _ => factor_unit R Z L hg x G) ha
  intro i hi x hx u v r e t hh
  exact hl i hi x hx u v r _ e t hh

end Segment
end DN
end FourTerm
