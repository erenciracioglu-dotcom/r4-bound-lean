module

public import FourTermBound.DVDSRaw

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

namespace Return
variable (R : Return O) (hV : Plane.Controlled p R.V) (e : Vec 32) (h : RealSize p O.a)

def sample (M : Modular O) (e : Vec 32) (i : Pt I.n) (u : Pt S.s) (v : Pt S.n)
    (r : Pt M.D.m) (x : Vec R.ℓ) :=
  DQ.Response S.F (S.F.G.prod
    (R.leftAt (R.V.solve (normalized I i) e) e u v x) (R.middleAt i u v))
      M.q (M.D.horiz r u v) (M.D.central r u v)

/-- DR (2), keeping the 32 spatial coordinates e fixed and
integrating the real output fiber, including its density. -/
def probe (M : Modular O) (h : RealSize p O.a) (e : Vec 32) : Probe M := fun i u v r =>
  R.V.jac * (if UnitBox (R.V.solve (normalized I i) e) then
    ∫ x, R.sample M e i u v r x ∂R.D.law h.two (O.real i) else 0)

def score (M : Modular O) (h : RealSize p O.a) (f : Pt I.n → ℝ) :=
  (∫ z, forecast M f (R.probe M h z) ∂cubeLaw 32) / S.μ

lemma sample_eq (M : Modular O) (i : Pt I.n) (u : Pt S.s) (v : Pt S.n)
    (r : Pt M.D.m) (x : Vec R.ℓ) :
    ((R.raw hV e).real h).test M i u v r x 0 = R.sample M e i u v r x := by
  change DQ.Response _ (S.F.G.prod (DT.move (((R.left_joint e x u).choose).point i v) 0)
    (((R.middle_joint u).choose).point i v)) _ _ _ = _
  rw [(R.left_joint e x u).choose_spec,(R.middle_joint u).choose_spec,sample]
  simp only [DT.move,add_zero]

lemma probe_eq (M : Modular O) :
    ((R.raw hV e).real h).original M = R.probe M h e := by
  funext i u v r
  change R.V.jac * (if (hV.walls e).valid (normalized I i) then
    ∫ x, ((R.raw hV e).real h).test M i u v r x 0 ∂R.D.law h.two (O.real i) else 0) = _
  simp only [probe,hV.valid,R.sample_eq hV e h M]

end Return
end DS
end FourTerm
