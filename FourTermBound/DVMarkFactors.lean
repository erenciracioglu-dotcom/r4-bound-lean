module

public import FourTermBound.DVLocalTransfer
public import FourTermBound.DVCommonMenu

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
abbrev SiteMaps (Z : Window A) := Pt I.n → Vec Z.item.d × Vec Z.item.k

variable (Y : Finset (SiteMaps Z)) {H : ℝ}
  (z z' : Mark A)

def middleMap : SiteMaps Z := fun i =>
  G.middle.eval (Fin.append (asReal i) (DS.Return.labels (S:=Z.setup) z.u z.v))

def leftAt := G.value z.s z.e z.t z.u z.v

def numerator := (R.system Z L).horiz z.r z.u z.v
def centralNum := (R.system Z L).central z.r z.u z.v

def menuKey (H : ℝ) := encode H (leftAt Z G z) L.q
  (numerator R Z L z) (centralNum R Z L z)

lemma factor_read (i : Pt I.n) :
    valueAt R Z L hg G z i =
      Response Z.item.F (Z.item.F.G.prod (leftAt Z G z) (middleMap Z G z i))
        L.q (numerator R Z L z) (centralNum R Z L z) := rfl

lemma numerator_mod (hn : Mark.Near (L.q^2) M z z') :
    Matches (L.q^2) (numerator R Z L z') (numerator R Z L z) ∧
    Matches (L.q^2) (centralNum R Z L z') (centralNum R Z L z) := by
  have hu : Matches (L.q^2) z.u z'.u := fun i => (hn.2.2 i).1
  have hv : Matches (L.q^2) z.v z'.v := fun i => (hn.2.1 i).1
  have he := args_mod hn.1.1.symm hu.symm hv.symm
  exact ⟨fun i => (L.X i).mod_eval he,fun i => (L.Y i).mod_eval he⟩

lemma from_units (s : Vec I.n) (e : Vec 32) (t : Vec (rest p A.a))
    (hs : UnitBox s) (he : UnitBox e) (ht : UnitBox t)
    (u : Pt Z.setup.s) (hu : u ∈ Z.setup.J.support)
    (v : Pt Z.setup.n) (hv : v ∈ Z.setup.V.support) :
    (⟨Z.intervals.piv.param s,Z.intervals.extra.param e,Z.intervals.other.param t,
      (source Z).indices.base,u,v⟩ : Mark A).inside (source Z) :=
  ⟨⟨hu,hv,Matches.same _ _⟩,((source Z).primary.param_mem s).mpr hs,
    ((source Z).extra.param_mem e).mpr he,((source Z).paired.param_mem t).mpr ht⟩

end Segment
end DN
end FourTerm
