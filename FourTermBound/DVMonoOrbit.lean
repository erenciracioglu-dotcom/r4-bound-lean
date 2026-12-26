module

public import FourTermBound.DVPureMap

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


open Signal.Selection
variable {G : Law d k} {Z : Pt n → Vec k}

def monoOrbit (X : Line n d) (Z : Pt n → Vec k) (hz : Pure Z) : Orbit n d k :=
  ⟨X,Z,line_affine X,hz.quad⟩

def correction (G : Law d k) (e u r : Vec d) :=
  G.cross e (u+r) + G.cross u r

lemma principal.mono (X : Line n d) (h : Pure Z) (y : Pt n) :
    principal (monoOrbit X Z h) y = (X y,Z y) := by
  simp only [principal,monoOrbit,map_zero,sub_zero]
  exact Prod.ext rfl (funext fun i => h.high y i)

lemma Pure.cross (G : Law d k) (X Y : Line n d) :
    Pure fun y => G.cross (X y) (Y y) := by
  refine ⟨fun j => ?_,by rw [map_zero,map_zero,Law.cross_zero],fun y => ?_⟩
  · simp only [Law.cross]
    exact Quadratic.sum univ _ fun i => Quadratic.sum univ _ fun l =>
      ((line_affine X i).mul_left _).product (line_affine Y l)
  rw [map_neg,map_neg]
  ext i
  simp [Law.cross]

lemma Pure.correction (G : Law d k) (E U R : Line n d) :
    Pure fun y => DH.correction G (E y) (U y) (R y) :=
  (Pure.cross G E (U+R)).add (Pure.cross G U R)

lemma triple (G : Law d k) (e u r : Signal.Pair d k) :
    G.prod e (G.prod u r) =
    (e.1+u.1+r.1,e.2+u.2+r.2+correction G e.1 u.1 r.1) := by
  simp only [Law.prod,correction,Prod.mk.injEq]
  constructor <;> abel

def direction (g : Orbit n d k) : Line n d where
  toFun x := g.X x-g.X 0
  map_zero' := sub_self _
  map_add' x y := by
    ext i
    have h := increment (g.aff i) y x
    simp only [Pi.sub_apply,Pi.add_apply]
    linarith only [h]

end DH
end FourTerm
