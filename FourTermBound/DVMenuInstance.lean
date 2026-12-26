module

public import FourTermBound.DVReadyFactors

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



def siteMenu :=
  Menu.book (B p) (Menu.cost p w) Z.item.F a₁ Y

variable {Z Y L G}
lemma small_menu (ha : ∀ i ∈ I.sites, |a₁ i| ≤ 1)
    (hY : (Y.card:ℝ) ≤ exp (Menu.cost p w)) :
    ListOK (finalBudget p w) (siteMenu Z a₁ Y) :=
  ⟨mem_insert_self _ _,book_size (final_cost A.big w) Z.data hY a₁,
    fun _ hc _ hi => book_bounds hc (ha _ hi)⟩

lemma Buffered.adapt (D : Buffered (Menu.cost p w) Z L G Y)
    (ha : ∀ i ∈ I.sites, |a₁ i| ≤ 1) :
    localList R Z L hg G a₁ (siteMenu Z a₁ Y) (L.q^2) (pieces (Menu.cost p w)) := by
  intro y hy
  have hz := Mark.sample_inside (source Z) hy
  have hh := final_cost A.big w
  refine ⟨_,entry_in (D.key R hh hz) (D.common _ hz),?_⟩
  intro z hz' hn i hi
  exact Menu.approximate (ha _ hi) (value_bounds R Z L hg G z i) (D.close_read R hg hh hz hz' hn i)

lemma under_ceiling (hx : 100 ≤ B p) : Menu.cost p w ≤ returnScale (budget p w)^(10^8:ℕ) := by
  have ht : 1 ≤ returnScale (budget p w) := one_le_pow₀
    (show 1 ≤ budget p w by linarith only [hx,budget_ge p w])
  exact pow_le_pow_right₀ ht (by decide : 8100000 ≤ (10^8:ℕ))

def matched (Y : Finset (SiteMaps Z)) (a : Pt I.n → ℝ) (R : Drawn A) :=
  winning Z a R ∧ ∃ (hg : R.Good) (L : Right Z) (G : Factors Z.outputs),
    Buffered (Menu.cost p w) Z L G Y ∧ alignedScore R Z L hg G a

lemma matched_adapted (ha : ∀ i ∈ I.sites, |a₁ i| ≤ 1)
    (hw : matched Y a₁ R) : adapted (siteMenu Z a₁ Y) Z a₁ R := by
  obtain ⟨hw,hg,L,G,hD,hs⟩ := hw
  exact ⟨hw,hg,L,G,hD.limited (under_ceiling A.big),hs,L.q^2,pow_pos L.pos _,
    (Menu.period (final_cost A.big w).large hD.small).le,hD.adapt R hg a₁ ha⟩

end Segment
end DN
end FourTerm
