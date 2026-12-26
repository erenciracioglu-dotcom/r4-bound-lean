module

public import FourTermBound.DVRawReading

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

open Parts
variable (Z : Window A) (L : Right Z) (hg : R.Good) (G : Factors Z.outputs)
  (a₁ : Pt I.n → ℝ) (N : Finset (Pt I.n → ℝ)) {M : ℕ}

open Menu DQ

variable (Y : Finset (SiteMaps Z)) {H : ℝ}
  (z z' : Mark A)



open Signal


variable {a₁}

def rawOutput (g : Pt A.total → Signal.Pair Z.item.d Z.item.k) :=
  ∃ (L : Right Z) (G : Factors Z.outputs), RawBounds Z L G Y ∧
    ∀ y ∈ Z.V.support, g y = evalPoint R Z L G y

variable {R Z Y}

def represented (Y : Finset (SiteMaps Z)) (a₁ : Pt I.n → ℝ) (R : Drawn A) :=
  R.Good ∧ ∃ g : Orbit A.total Z.item.d Z.item.k,
    DI.threshold (B p) ≤ Z.item.score Z.V (a₁ ∘ R.R.site) g ∧
      Signal.Contact (B p) (DI.threshold (B p)) Z.item.F Z.V.support
        (a₁ ∘ R.R.site) g.X g.Z (rawOutput R Z Y)

theorem represented.factor (ha : ∀ i ∈ I.sites, |a₁ i| ≤ 1)
    (h : represented Y a₁ R) : factorized Y a₁ R := by
  obtain ⟨hg,g,hv,hh⟩ := h
  have hf : ∀ y ∈ Z.V.support, |(a₁ ∘ R.R.site) y| ≤ 1 :=
    fun y hy => ha _ (R.R.into (Z.fits.subset hy))
  obtain ⟨G',⟨L,G,hG,he⟩,v,hw,ht⟩ := hh.transfer A.big Z.V.present hf le_rfl hv
  refine ⟨⟨hg,g,hv⟩,hg,L,moveCenter Z G v,hG.fit hw,?_⟩
  unfold alignedScore
  have hp : 0 < DI.threshold (B p) := exp_pos _
  apply le_trans (show 3*DI.threshold (B p)/4 ≤ 98*DI.threshold (B p)/100 by
    linarith only [hp]) (ht.le.trans_eq ?_)
  apply avg.congr
  intro y hy
  rw [he y hy,move_read]
  rfl

def contacts (Q : Rule (Drawn A)) :=
  ∀ (Z : Window A) (a : Pt I.n → ℝ), (∀ i ∈ I.sites, |a i| ≤ 1) →
    bothSigns I a → spreads Z →
    DI.threshold (B p) ≤ Q.prob (winning Z a) →
      ∃ Y : Finset (SiteMaps Z), (Y.card:ℝ) ≤ exp (Menu.cost p w) ∧
        exp (-(finalBudget p w)) ≤ Q.prob (represented Y a)

theorem contacts.sufficient {Q : Rule (Drawn A)} (h : contacts Q) : factorization Q := by
  intro Z a ha hs hv hw
  obtain ⟨Y,hY,hp⟩ := h Z a ha hs hv hw
  exact ⟨Y,hY,hp.trans (Rule.prob_mono fun _ _ hg => hg.factor ha)⟩

end Segment
end DN
end FourTerm
