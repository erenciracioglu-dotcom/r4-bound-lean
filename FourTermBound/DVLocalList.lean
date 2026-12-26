module

public import FourTermBound.DVForecastPacking
public import FourTermBound.DVPreparedList
public import FourTermBound.DVPieceSample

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

def valueAt (z : Mark A) (i : Pt I.n) :=
  G.read (R.modular Z L hg) i z.s z.e z.t z.r z.u z.v

def signedAt (y : Pt A.total) := a₁ (R.R.site y) *
  valueAt R Z L hg G (Mark.atSample A y) (R.R.site y)

def alignedScore :=
  3*DI.threshold (B p)/4 ≤ avg Z.V.support (signedAt R Z L hg G a₁)

/-- A pointwise approximation, uniform on the neighborhood of
each sample across all ambient sites. -/
def localList (q M : ℕ) :=
  ∀ y ∈ Z.V.support, ∃ g ∈ N,
    ∀ z : Mark A, z.inside (source Z) → Mark.Near q M (Mark.atSample A y) z →
    ∀ i ∈ I.sites, g i ≤ 1 + a₁ i * valueAt R Z L hg G z i ∧
      1 + a₁ i * valueAt R Z L hg G z i ≤ g i + DI.threshold (B p)/8

lemma value_bounds (z : Mark A) (i : Pt I.n) :
    0 ≤ valueAt R Z L hg G z i ∧ valueAt R Z L hg G z i ≤ 1 :=
  Z.item.F.cap _ _

lemma sample_cap (ha : ∀ i ∈ I.sites, |a₁ i| ≤ 1) (y : Pt A.total) (hy : y ∈ Z.V.support) :
    1 + signedAt R Z L hg G a₁ y ≤ 2 := by
  have hb := R.R.into (Z.fits.subset hy)
  obtain ⟨hl,hu⟩ := value_bounds R Z L hg G (Mark.atSample A y) (R.R.site y)
  have he := mul_le_mul_of_nonneg_right (abs_le.mp (ha _ hb)).2 hl
  unfold signedAt
  linarith only [hu,he]

variable {N R Z L hg G a₁} {D : Plan Z.V q M} {x : Fin A.total → ℕ}
  (ht : exp (B p) * (M:ℝ)^4 ≤ T p)
  (hn : localList R Z L hg G a₁ N q M)
  (hx : x ∈ D.starts) (hw : J.V = D.piece x)

include ht hn hx hw in
lemma localList.entry :
    ∃ g ∈ N, J.belowFactor R Z L hg G a₁ g ∧
      ∀ z ∈ J.V.support,
        1 + signedAt R Z L hg G a₁ z ≤ g (R.R.site z) + DI.threshold (B p)/8 := by
  have hi := (source Z).cell_interior J D hw hx ht
  have hl := fun u v r => (source Z).still_sees J D hw hx (u:=u) (v:=v) (r:=r)
  obtain ⟨y,hy⟩ := J.V.present
  have hs : J.V.support ⊆ Z.V.support := by rw [hw]; exact D.inside hx
  obtain ⟨g,hg',he⟩ := hn y (hs hy)
  have hh (z : Mark A) (hz : z.inside J) :=
    he z (Mark.included (source Z) hi hl hz)
      (Mark.nearby (source Z) J D hw ht (Mark.sample_inside J hy) hz)
  refine ⟨g,hg',?_,?_⟩
  · intro i h u v r s e t ho
    exact (hh ⟨s,e,t,r,u,v⟩ ho i h).1
  intro z hz
  exact (hh _ (Mark.sample_inside J hz) _ (R.R.into (Z.fits.subset (hs hz)))).2

end Segment
end DN
end FourTerm
