module

public import FourTermBound.DVMarkFactors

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


/-- The size conditions needed for the left and rational factors,
together with membership and stability of the middle reading. -/
structure Buffered (H : ℝ) (Z : Window A) (L : Right Z) (G : Factors Z.outputs)
    (Y : Finset (SiteMaps Z)) : Prop where
  small : (L.q:ℝ) ≤ exp H
  bounded : ∀ z : Mark A, z.inside (source Z) →
    Bounded (leftAt Z G z).1 (exp H) ∧ Bounded (leftAt Z G z).2 (exp H)
  common : ∀ z : Mark A, z.inside (source Z) → middleMap Z G z ∈ Y
  stable : ∀ z z' : Mark A, z.inside (source Z) → z'.inside (source Z) →
    Mark.Near (L.q^2) (pieces H) z z' → middleMap Z G z' = middleMap Z G z
  slow : ∀ z z' : Mark A, z.inside (source Z) → z'.inside (source Z) →
    Mark.Near (L.q^2) (pieces H) z z' →
    Bounded ((leftAt Z G z').1-(leftAt Z G z).1) (exp (-(20*H))) ∧
    Bounded ((leftAt Z G z').2-(leftAt Z G z).2) (exp (-(20*H)))

namespace Buffered
variable {Z L G Y z z'} (D : Buffered H Z L G Y)

include D
lemma limited (h : H ≤ returnScale (budget p w) ^ (10^8:ℕ)) :
    G.limited Z.intervals := by
  intro s e t hs he ht u hu v hv
  obtain ⟨hl,hr⟩ := D.bounded _ (from_units Z s e t hs he ht u hu v hv)
  exact ⟨fun i => (hl i).trans (exp_monotone h),fun j => (hr j).trans (exp_monotone h)⟩

lemma key (h : Budget (B p) H b) (hz : z.inside (source Z)) :
    menuKey R Z L G z H ∈ keys Z.item.d Z.item.k H :=
  encode_mem h.large (D.bounded z hz).1 (D.bounded z hz).2 L.pos D.small _ _

lemma close_read (h : Budget (B p) H b) (hz : z.inside (source Z))
    (hz' : z'.inside (source Z)) (hn : Mark.Near (L.q^2) (pieces H) z z') (i : Pt I.n) :
    |valueAt R Z L hg G z' i -
      Menu.read Z.item.F H (menuKey R Z L G z H) (middleMap Z G z i)| ≤ DI.threshold (B p)/16 := by
  obtain ⟨hx,hy⟩ := numerator_mod R Z L z z' hn
  obtain ⟨hs,ht⟩ := D.slow z z' hz hz' hn
  rw [factor_read,D.stable z z' hz hz' hn]
  exact accuracy h Z.data (D.bounded z' hz').1 hs ht L.pos hx hy _

end Buffered

end Segment
end DN
end FourTerm
