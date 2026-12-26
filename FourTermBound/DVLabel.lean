module

public import FourTermBound.DVModInput
public import FourTermBound.DVBranch

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


open Grid Smoothing
attribute [local irreducible] B P T
namespace DT
variable {p d m k : ℕ} {w : ℝ} {I : Box} {U : Fiber I d} {S : Setup p w U m k}
    {O : Outputs S} (M : Modular O) (Y : Label O)

namespace Label

def prefixAt (Y : Label O) (i : Pt I.n) (u : Pt S.s) (v : Pt S.n) :=
  S.F.G.prod (move ((Y.left u).point i v) (mat Y.A (O.real i - Y.z)))
    ((Y.middle u).point i v)

def evalAt (M : Modular O) (Y : Label O) (i : Pt I.n) (u : Pt S.s) (v : Pt S.n) :=
  DQ.Response S.F (Y.prefixAt i u v) M.q

lemma test (i : Pt I.n) (u : Pt S.s) (v : Pt S.n) :
    DQ.TestMod M.D.M (Y.evalAt M i u v) :=
  DQ.response_test _ _ M.pos M.depth

def density (M : Modular O) (Y : Label O) (i : Pt I.n) (u : Pt S.s) (v : Pt S.n) :=
  M.D.conditional i (O.deck i) u v (Y.evalAt M i u v)

variable (L : DQ.Branch M.D)

def factors (Y : Label O) (L : DQ.Branch M.D) : Factors S O.a where
  left := Y.left
  middle := Y.middle
  right := L.right M.q
  A := Y.A
  M := L.coeff M.q
  Q u i v := M.D.output (L.sub i u v) u v
  degree := L.output_mixed

lemma adjusted_eq (i : Pt I.n) (u : Pt S.s) (v : Pt S.n) :
    L.adjusted i (O.deck i) u v (Y.evalAt M i u v) =
      (Y.factors M L).score O.E O.H Y.z i u v := by
  simp only [DQ.Branch.adjusted,evalAt,DQ.Response,DQ.Branch.pair_linear,
    Factors.score,Factors.restored,factors,DQ.Branch.right_eval]
  rfl

def term (Y : Label O) (L : DQ.Branch M.D) (hL : (L.g:ℝ) ≤ exp (B p^200)) : Term O where
  q := L.g
  pos := L.pos
  small := hL
  gate i b u v := L.agree i (linear O.H b) u v
  K := Y.factors M L
  z := Y.z
  R := Y.R
  det := Y.det
  det_cap := Y.det_cap

lemma term_allowed (hL : (L.g:ℝ) ≤ exp (B p^200)) (i : Pt I.n) (u : Pt S.s) (v : Pt S.n) :
    (Y.term M L hL).allowed i u v ↔ L.agree i (O.deck i) u v := by
  simp only [Term.allowed,term,← M.step]
  exact L.agree_congr (DQ.match_rems _ _) ((DQ.match_rems _ _).linear _)
    (DQ.match_rems _ _) (DQ.match_rems _ _)

def scale (Y : Label O) :=
  Y.det * (radius (B p))⁻¹^O.a * massFactor O.N

lemma price (hL : (L.g:ℝ) ≤ exp (B p^200)) :
    (Y.term M L hL).price = L.mass * Y.scale := by
  simp only [Term.price,term,DQ.Branch.mass,M.step,scale,mul_assoc]

end Label
end DT
end FourTerm
