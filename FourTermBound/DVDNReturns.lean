module

public import FourTermBound.DVDNDrawn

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

def winning (Z : Window A) (a : Pt I.n → ℝ) (L : Drawn A) : Prop :=
  L.Good ∧ Z.item.hit Z.V (a ∘ L.R.site) (DI.threshold (B p))

def returned (Z : Window A) (a : Pt I.n → ℝ) (L : Drawn A) (h : RealSize p A.a) : Prop :=
  ∃ (g : L.Good) (H : Right Z) (G : DS.Factors Z.outputs),
    G.limited Z.intervals ∧
      exp (-(B p^5))/4 ≤ (L.model Z).score Z.intervals (L.modular Z H g) A.big h a
        (G.read (L.modular Z H g))

/-- DS (1) implies (2)-(3) on the same group and physical slice,
only for the chosen law. The selected path must come from the event
of (1). -/
def Returns (Q : Rule (Drawn A)) : Prop :=
  ∀ (Z : Window A) (a : Pt I.n → ℝ), (∀ i ∈ I.sites, |a i| ≤ 1) →
    exp (-(B p^5)) ≤ Q.prob (winning Z a) →
    ∀ h : RealSize p A.a, ∃ L ∈ Q.nodes, winning Z a L ∧ returned Z a L h

lemma occurs {α : Type} {Q : Rule α} {R : α → Prop} (h : 0 < Q.prob R) :
    ∃ i ∈ Q.nodes, R i := by
  unfold Rule.prob at h
  obtain ⟨i,hi,he⟩ := Q.select le_rfl h
  exact ⟨i,hi,by by_contra hx;simp [hx] at he⟩

variable {Q : Rule (Drawn A)} {Z : Window A}

lemma target_lt (hf : Sparse I f)
    (h : exp (-(B p^5)) ≤ Q.prob (winning Z (fun i => f i-(1+c)*t))) :
    (1+c)*t < 1 := by
  obtain ⟨L,_,_,g,hg⟩ := occurs ((exp_pos _).trans_le h)
  obtain ⟨z,hz,hs⟩ := avg.select ((exp_pos _).trans_le hg) Z.V.present
  have hl := (hf.bounds _ (L.R.into (Z.fits.subset hz))).2
  have hh : 0 ≤ g.test Z.item.F z := (Z.item.F.cap _ _).1
  exact lt_of_not_ge fun hu => hs.not_ge
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hl.trans hu)) hh)

lemma signed (hf : Sparse I f) (hc : 0 < c) (ht : 0 < t)
    (h : exp (-(B p^5)) ≤ Q.prob (winning Z (fun i => f i-(1+c)*t))) :
    ∀ i ∈ I.sites, |f i-(1+c)*t| ≤ 1 := by
  intro i hi
  obtain ⟨h₁,h₂⟩ := hf.bounds i hi
  have hv := target_lt hf h
  have hz : 0 ≤ (1+c)*t := by positivity
  exact abs_le.mpr ⟨by linarith only [h₁,hv],by linarith only [h₂,hz]⟩

end DN
end FourTerm
