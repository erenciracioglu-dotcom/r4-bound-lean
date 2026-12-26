module

public import FourTermBound.DVPieceSample
public import FourTermBound.DVMenuReading
public import FourTermBound.DVReindex
public import FourTermBound.DVSimpleInputs
public import FourTermBound.DVTwoProjections

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DI.Sample DN DN.Menu DN.Parts DQ
namespace DH
variable {I J : Box} {m n d k q M N D : ℕ} {b H r c : ℝ}
    {F : Test d k} {A : DI.Item} {P : DI.Sample.Path n m} {S : Progressions m}
    {U : Fin I.n → ℕ} {w : Pt n → ℝ}

def pointAt (g : Orbit n d k) (y : Pt n) := (g.X y,g.Z y)

def still (n : ℕ) (x : Signal.Pair d k) : Orbit n d k :=
  ⟨fun _ => x.1,fun _ => x.2,fun _ => Affine.const _,fun _ => Quadratic.const _⟩

def product (G : Law d k) (g h : Orbit n d k) : Orbit n d k where
  X y := g.X y+h.X y
  Z y := g.Z y+h.Z y+G.cross (g.X y) (h.X y)
  aff j := (g.aff j).add (h.aff j)
  quad l := by
    apply ((g.quad l).add (h.quad l)).add
    simp only [Law.cross]
    apply Quadratic.sum
    intro i
    apply Quadratic.sum
    intro j
    exact ((g.aff i).mul_left _).product (h.aff j)

def placed (F : Test d k) (H : ℝ) (j : DN.Menu.Key d k) (g : Orbit n d k) : Orbit n d k :=
  product F.G (product F.G (still n (DN.Menu.point H j.1.1,DN.Menu.point H j.1.2)) g)
    (still n (DQ.pair j.2.1 j.2.2.1 j.2.2.2))

lemma placed_read (F : Test d k) (H : ℝ) (j : DN.Menu.Key d k) (g : Orbit n d k) (y : Pt n) :
    (placed F H j g).test F y = DN.Menu.read F H j (pointAt g y) := rfl

end DH
end FourTerm
