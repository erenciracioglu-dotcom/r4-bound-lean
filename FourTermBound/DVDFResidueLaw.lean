module

public import FourTermBound.DVDFPushLaw
public import FourTermBound.DVDFObserveRoot
public import FourTermBound.DVDFLocalInput

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing DQ
namespace DF.Residues
variable {β : Type} [DecidableEq β] {n m D q r : ℕ} {x z p o : Pt n}
  {t u s : Finset β} {i : β} {w y : β → Pt n} {L : β → ℕ} {B b : ℝ}

open Tensor Tensor.Peel DE.Branch DI DI.Sample
variable {V : Progressions n} {a d : Pt n → ℝ} {l c v : ℝ}

attribute [local irreducible] npowRec

open DI.Sample
variable [Fintype β] {U : Fin n → ℕ} {S : Progressions m} {M : Finset ℕ}
  {φ : Slopes n m → Pt n → ℝ}


def roads (n m q : ℕ) : Finset (DI.Sample.Path n m) :=
  (Fintype.piFinset fun _ : Fin n => cube m q) ×ˢ cube n q

def reduce (q : ℕ) (A : DI.Sample.Path n m) : DI.Sample.Path n m :=
  (fun i => rems q (A.1 i), rems q A.2)

def paths (n m : ℕ) (L : β → ℕ) (i : β) := uniform (roads n m (L i))

/-- Reference row conditional on the observed slope matrix and root. -/
def draw (D q : ℕ) (A : DI.Sample.Path n m) (t : Pt m) : Pt n :=
  rems q (A.2 + times D (motion A.1 t))

def row (D q : ℕ) (A : DI.Sample.Path n m) :=
  push (uniform (cube m q)) (draw D q A)

def sampler (L : β → ℕ) (B : ℝ) (U : Fin n → ℕ) (S : Progressions m) (V : Progressions n) :
    Link (Pt n) (DI.Sample.Path n m) β (Pt n) (DI.Sample.Path n m) where
  μ := sites n L
  ν := paths n m L
  K i := row S.step (L i)
  m := uniform V.box.sites
  n := uniform (choices m U ×ˢ V.box.sites)
  X := observation L
  Y A i := reduce (L i) A
  z _ := 0
  y _ := (0,0)
  s := univ
  H := Link.ordering univ
  r := ⌈B^16⌉₊

def test (V : Progressions n) (φ : Slopes n m → Pt n → ℝ) (A : DI.Sample.Path n m) :=
  φ A.1 (V.point A.2)

/-- All weights here are arbitrary. This is a finite identity of linear maps. -/
def Identifies (L : β → ℕ) (B : ℝ) (U : Fin n → ℕ) (S : Progressions m)
    (V : Progressions n) (M : Finset ℕ) :=
  ∀ (a : Pt n → ℝ) (φ : Slopes n m → Pt n → ℝ),
    Translate.perCell U S V M a φ =
      (sampler L B U S V).pairing (weight V a) (test V φ)


end DF.Residues
end FourTerm
