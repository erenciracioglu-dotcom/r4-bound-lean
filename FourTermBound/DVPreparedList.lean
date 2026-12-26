module

public import FourTermBound.DVSampleAccount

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

variable (Z : Window A) (L : Right Z) (hg : R.Good) (G : Factors Z.outputs)
  (a₁ : Pt I.n → ℝ) (M : Finset (Pt I.n → ℝ))
  {β : Type} (s : Finset β) (V : β → Segment A b) (c : β → Pt I.n → ℝ)


/-- A single fixed list is used on all paths of the retained event.
All values refer to the input sample and its own physical labels. -/
structure ListOK (b : ℝ) (M : Finset (Pt I.n → ℝ)) : Prop where
  one : (fun _ => 1) ∈ M
  size : (M.card:ℝ) ≤ exp b
  bounds : ∀ g ∈ M, ∀ x ∈ I.sites, 0 ≤ g x ∧ g x ≤ 2

def Prepared (b : ℝ) (M : Finset (Pt I.n → ℝ)) (Z : Window A)
    (a₁ : Pt I.n → ℝ) (R : Drawn A) : Prop :=
  winning Z a₁ R ∧
  ∃ (hg : R.Good) (L : Right Z) (G : Factors Z.outputs),
    G.limited Z.intervals ∧
    ∃ (β : Type) (s : Finset β) (V : β → Segment A b) (c : β → Pt I.n → ℝ),
      (source Z).Packing s V ∧
      (∑ i ∈ s, ((V i).V.support.card:ℝ)) ≤ Z.V.support.card ∧
      (∀ i ∈ s, c i ∈ M ∧ (V i).belowFactor R Z L hg G a₁ (c i)) ∧
      successful R Z s V c

def Lists (Q : Rule (Drawn A)) (b : ℝ) : Prop :=
  ∀ (Z : Window A) (a : Pt I.n → ℝ), (∀ i ∈ I.sites, |a i| ≤ 1) →
    DI.threshold (B p) ≤ Q.prob (winning Z a) →
      ∃ M, ListOK b M ∧ exp (-b) ≤ Q.prob (Prepared b M Z a)

variable {Z a₁ M R}
theorem from_parts (hb : B p ≤ b) (he : B p ^ 6 ≤ b)
    (ha : ∀ i ∈ I.sites, |a₁ i| ≤ 1) (hl : ListOK b M)
    (hp : Prepared b M Z a₁ R) (hc : checked h R M b) : returned Z a₁ R h := by
  obtain ⟨_,hg,L,G,hd,β,s,V,c,hpack,hcount,hm,hpos⟩ := hp
  have ht := hc _ hl.one (raiseTo Z hb)
  rw [raise_same,along,avg.const (raiseTo Z hb).V.present] at ht
  have hu : (source Z).scalarMean R h (fun _ => 1) ≤ 1 + 2*exp (-b) := by
    linarith only [(abs_le.mp ht).1]
  have hw := packed_factor R h Z L hg G s V c a₁ hb hpack
    (fun i hi x hx => (hl.bounds _ (hm i hi).1 x hx).1) ha (fun i hi => (hm i hi).2)
  have hf (i) (hi : i ∈ s) : (V i).along R (c i) ≤ (V i).scalarMean R h (c i) + 2*exp (-b) := by
    linarith only [(abs_le.mp (hc _ (hm i hi).1 (V i))).2]
  refine ⟨hg,L,G,hd,?_⟩
  exact account R h s V c (Z.V.support.card:ℝ)
    (by exact_mod_cast card_pos.mpr Z.V.present) (list_cost A.big he) hcount hf hpos hu hw

variable {h} {Q : Rule (Drawn A)}
theorem lists_return (hb : B p ≤ b) (he : B p ^ 6 ≤ b)
    (hs : ScalarBound h Q b) (hp : Lists Q b) : Returns Q := by
  intro Z a ha hw ht
  obtain ⟨M,hl,hm⟩ := hp Z a ha hw
  obtain ⟨R,hr,hp,hc⟩ := menu_exists hs (A.big.trans hb)
    (fun g hg i hi => by
      rw [abs_of_nonneg (hl.bounds g hg i hi).1]
      exact (hl.bounds g hg i hi).2) hl.size (Prepared b M Z a) (fun _ h => h.1.1) hm
  exact ⟨R,hr,hp.1,from_parts ht hb he ha hl hp hc⟩

end Segment
end DN
end FourTerm
