module

public import FourTermBound.DVRealShift

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


open Grid Smoothing
attribute [local irreducible] B T P
namespace DT
variable {p d m k a : ℕ} {w : ℝ} {I : Box} {U : Fiber I d}

/-- At fixed auxiliary parameters. The left and right factors here are evaluated
after the two affine substitutions and before the central adjustments. -/
structure Factors (S : Setup p w U m k) (a : ℕ) where
  left : Pt S.s → Joint I.n S.n m k
  middle : Pt S.s → Joint I.n S.n m k
  right : Pt S.s → Joint I.n S.n m k
  A : Fin k → Vec a
  M : Fin k → Vec a
  Q : Pt S.s → Pt I.n → Pt S.n → Pt a
  degree : ∀ u l, Mixed fun i v => (Q u i v l:ℝ)

namespace Factors
variable {S : Setup p w U m k} (K : Factors S a) (E : Fin a → Vec d)
    (H : Fin a → Pt d) (z : Vec a)

def original (u : Pt S.s) :=
  (((K.left u).prod S.F.G (K.middle u)).prod S.F.G (K.right u))

def combined (u : Pt S.s) :=
  (K.original u).shift (S.correction K.A E z K.M (K.Q u))
    (S.correction_degree K.A E z K.M (K.degree u))

def coeff : Fin k → Vec d :=
  fun r i => -(matrix (composeReal K.A E (chartWidth (B p) w)) K.M H r i)

/-- Direct evaluation of the group product with DT (4) and DQ (5). -/
def restored (i : Pt I.n) (u : Pt S.s) (v : Pt S.n) :=
  S.F.G.prod
    (S.F.G.prod
      (move ((K.left u).point i v) (mat K.A (mat E (S.localArg i) - z)))
      ((K.middle u).point i v))
    (move ((K.right u).point i v) (action K.M (linear H (S.beta i) - K.Q u i v)))

lemma combined_eq (i : Pt I.n) (u : Pt S.s) (v : Pt S.n) :
    K.restored E H z i u v =
      move ((K.combined E z u).point i v) (action (K.coeff E H) (S.beta i)) := by
  rw [restored,three_prod,← Joint.prod_point,← Joint.prod_point]
  unfold Setup.beta Setup.localArg
  rw [add_adjustments]
  simp only [combined,original,Joint.shift,Joint.point,move,Setup.correction,add_assoc]
  rfl

def score (i : Pt I.n) (u : Pt S.s) (v : Pt S.n) :=
  S.F.F (K.restored E H z i u v).1 (K.restored E H z i u v).2

theorem score_eq (i : Pt I.n) (u : Pt S.s) (v : Pt S.n) :
    K.score E H z i u v =
      (K.combined E z u).atXY S.F i v (action (K.coeff E H) (S.beta i)) := by
  rw [score,combined_eq]
  rfl

end Factors
end DT
end FourTerm
