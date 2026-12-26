module

public import FourTermBound.DVMarkFactors
public import FourTermBound.DVBlockExtension
public import FourTermBound.DVStretchCost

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
variable (J : Segment A b) (R : Drawn A)

open Parts
variable (Z : Window A) (L : Right Z) (hg : R.Good) (G : Factors Z.outputs)
  (a₁ : Pt I.n → ℝ) (N : Finset (Pt I.n → ℝ)) {M : ℕ}

open Menu DQ

variable (Y : Finset (SiteMaps Z)) {H : ℝ}
  (z z' : Mark A)



open Stretch
namespace Mark

def atLeft (Z : Window A) (z : Mark A) : Vec (rest p A.a + outside Z.setup) :=
  Fin.append z.t (DS.Return.args (S:=Z.setup) z.s z.e z.u z.v)

def legalLeft (Z : Window A) : Vec (rest p A.a + outside Z.setup) → Prop :=
  let W := source Z
  Stretch.join (fun t => t ∈ W.paired.region)
    (Stretch.join (Stretch.join (fun s => s ∈ W.primary.region) (fun e => e ∈ W.extra.region))
      (Stretch.join (onProduct W.large) (onProduct W.smallPart)))

lemma left_witness {x : Vec (rest p A.a + outside Z.setup)} (hx : legalLeft Z x) :
    ∃ z, inside z (source Z) ∧ atLeft Z z = x := by
  obtain ⟨t,_,ht,⟨_,_,⟨s,e,hs,he,rfl⟩,⟨_,_,⟨v,hv,rfl⟩,⟨u,hu,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := hx
  exact ⟨⟨s,e,t,(source Z).indices.base,u,v⟩,⟨⟨hu,hv,Matches.same _ _⟩,hs,he,ht⟩,rfl⟩

variable {Z z z'} (h : Budget (B p) H b)
  (hz : inside z (source Z)) (hz' : inside z' (source Z))
  (hn : Near q (pieces H) z z')

lemma parts_motion (hn : Near q M z z') :
    (∀ i, |z.s i - z'.s i| ≤ 2/(M:ℝ)) ∧
    (∀ i, |z.e i - z'.e i| ≤ 2/(M:ℝ)) ∧
    (∀ i, |z.t i - z'.t i| ≤ 2/(M:ℝ)) := by
  have ht : ∀ i : Fin (I.n+32+rest p A.a),
      |Fin.append (Fin.append z.s z.e) z.t i -
        Fin.append (Fin.append z'.s z'.e) z'.t i| ≤ 2/(M:ℝ) := hn.1.2
  exact ⟨fun i => by simpa using ht (Fin.castAdd (rest p A.a) (Fin.castAdd 32 i)),
    fun i => by simpa using ht (Fin.castAdd (rest p A.a) (Fin.natAdd I.n i)),
    fun i => by simpa using ht (Fin.natAdd (I.n+32) i)⟩

include h hz hz' hn in
lemma real_motion :
    Bridge (fun t => t ∈ (source Z).paired.region) (steps H) z.t z'.t ∧
    Bridge (Stretch.join (fun s => s ∈ (source Z).primary.region)
      (fun e => e ∈ (source Z).extra.region)) (steps H)
      (Fin.append z.s z.e) (Fin.append z'.s z'.e) := by
  obtain ⟨hp,he,ht⟩ := parts_motion hn
  exact ⟨continuous_axis _ hz.2.2.2 hz'.2.2.2 h.extends_far h.extends_little ht,
    (continuous_axis _ hz.2.1 hz'.2.1 h.extends_far h.extends_little hp).pairing
      (continuous_axis _ hz.2.2.1 hz'.2.2.1 h.extends_far h.extends_little he)⟩

end Mark

end Segment
end DN
end FourTerm
