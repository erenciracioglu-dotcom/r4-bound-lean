module

public import FourTermBound.DVDSSlice

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Local MeasureTheory DT CX
attribute [local irreducible] K E B P T rank
namespace DS

variable {p d m k C : ℕ} {w t δ : ℝ} {I : Box} {U : Fiber I d} {S : Setup p w U m k}
    {O : Outputs S} {M : Modular O} {f : Pt I.n → ℝ}

variable (W : Model O) (J : Long O) (G : Factors O)

/-- A test on the original long real intervals and the original
modular and actual labels. -/
abbrev Reading (M : Modular O) :=
  Pt I.n → Vec I.n → Vec 32 → Vec (rest p O.a) → Pt M.D.m → Pt S.s → Pt S.n → ℝ

def Factors.value (s : Vec I.n) (e : Vec 32) (x : Vec (rest p O.a)) (u : Pt S.s) (v : Pt S.n) :=
  G.left.eval (Fin.append x (Return.args (S:=S) s e u v))

def Factors.read (M : Modular O) : Reading M := fun i s e x r u v =>
  DQ.Response S.F (S.F.G.prod (G.value s e x u v)
    (G.middle.eval (Fin.append (asReal i) (Return.labels (S:=S) u v))))
    M.q (M.D.horiz r u v) (M.D.central r u v)

def Factors.limited :=
  ∀ (s : Vec I.n) (e : Vec 32) (x : Vec (rest p O.a)), UnitBox s → UnitBox e → UnitBox x →
    ∀ u ∈ S.J.support, ∀ v ∈ S.V.support,
      let z := G.value (J.piv.param s) (J.extra.param e) (J.other.param x) u v
      Bounded z.1 (leftPrice p w) ∧ Bounded z.2 (leftPrice p w)

namespace Model

lemma agree (hb : 100 ≤ B p) (s : Vec I.n) (e : Vec 32)
    (u : Pt S.s) (v : Pt S.n) (x : Vec (rest p O.a)) :
    (W.realize J G hb).leftAt s e u v x =
      G.value (J.piv.param s) (J.extra.param e) (J.other.param x) u v := by
  change (G.left.compose J.offset J.length).eval (Fin.append x (Return.args (S:=S) s e u v)) = _
  rw [Factor.compose_eval,J.point]
  rfl

lemma limited (hb : 100 ≤ B p) (hg : G.limited J) : (W.realize J G hb).Small := by
  intro s e hs he u hu v hv x hx
  rw [W.agree J G hb s e u v x]
  exact hg s e x hs he hx u hu v hv

/-- DR (2) on the original intervals. The pivot in each product
output is chosen by largest slope after scaling to the unit interval.
The spatial Jacobian includes all inverse pivot widths. -/
def probe (M : Modular O) (hb : 100 ≤ B p) (h : RealSize p O.a)
    (A : Reading M) (e : Vec 32) : Probe M := fun i u v r =>
  let s := (W.plane J).solve (normalized I i) e
  (W.plane J).jac * (if UnitBox s then
    ∫ x, A i (J.piv.param s) (J.extra.param e) (J.other.param x) r u v
      ∂(W.D.normalize J.other hb).law h.two (O.real i) else 0)

def score (M : Modular O) (hb : 100 ≤ B p) (h : RealSize p O.a)
    (f : Pt I.n → ℝ) (A : Reading M) :=
  (∫ e, forecast M f (W.probe J M hb h A e) ∂cubeLaw 32) / S.μ

end Model
end DS
end FourTerm
