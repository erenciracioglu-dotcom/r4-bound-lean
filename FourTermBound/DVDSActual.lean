module

public import FourTermBound.DVDSOriginal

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

namespace Model

lemma sample_eq (M : Modular O) (hb : 100 ≤ B p) (e : Vec 32) (i : Pt I.n)
    (u : Pt S.s) (v : Pt S.n) (r : Pt M.D.m) (x : Vec (rest p O.a)) :
    (W.realize J G hb).sample M e i u v r x =
      G.read M i (J.piv.param ((W.plane J).solve (normalized I i) e))
        (J.extra.param e) (J.other.param x) r u v := by
  exact congrArg (fun a => DQ.Response S.F (S.F.G.prod a
    (G.middle.eval (Fin.append (asReal i) (Return.labels (S:=S) u v))))
      M.q (M.D.horiz r u v) (M.D.central r u v))
    (W.agree J G hb ((W.plane J).solve (normalized I i) e) e u v x)

lemma probe_eq (M : Modular O) (hb : 100 ≤ B p) (h : RealSize p O.a) (e : Vec 32) :
    (W.realize J G hb).probe M h e = W.probe J M hb h (G.read M) e := by
  funext i u v r
  change (W.plane J).jac * (if UnitBox ((W.plane J).solve (normalized I i) e) then
    ∫ x, (W.realize J G hb).sample M e i u v r x
      ∂(W.D.normalize J.other hb).law h.two (O.real i) else 0) = _
  have he := funext (W.sample_eq J G M hb e i u v r)
  rw [he]
  rfl

theorem score_eq (M : Modular O) (hb : 100 ≤ B p) (h : RealSize p O.a) (f : Pt I.n → ℝ) :
    (W.realize J G hb).score M h f = W.score J M hb h f (G.read M) := by
  rw [Return.score,score,funext (W.probe_eq J G M hb h)]

theorem repaired (M : Modular O) (call : Call p C δ w t I f U)
    (hg : GroupSize C t m k) (ht : U.W.mem S.b) (ha : Nonempty (DL.Axes O))
    (hb : G.limited J) {g : Pt I.n → ℝ}
    (hs : exp (-(B p^5))/4 ≤ W.score J M call.forecast.large (enough_pairs call O hg) g
      (G.read M)) : Repaired M g := by
  refine ⟨ht,ha,W.realize J G call.forecast.large,W.F,J.piv,J.extra,rfl,
    (W.limited J G _ hb).bound call,?_⟩
  intro h
  rw [W.score_eq]
  exact hs

end Model
end DS
end FourTerm
