module

public import FourTermBound.DVPackPrice
public import FourTermBound.DVScalarProbe
public import FourTermBound.DVReadContinuous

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

variable (Z : Window A) (L : Right Z) (hg : R.Good) (x : Pt I.n)
    (u : Pt A.small.n) (v : Pt A.large.n) (r : Pt A.longs)
    (F : Reading (R.modular Z L hg))

def flatten (x : Pt I.n) : Panel A := fun u v r e t =>
  F x (R.R.frame.unscaled.solve (normalized I x) e) e t r u v

lemma line_formula (e : Vec 32) :
    (R.model Z).probe Z.intervals (R.modular Z L hg) A.big h F e x u v r =
      (source Z).lineRead R h x (flatten R Z L hg F x u v r) e := by
  unfold Model.probe
  rw [real_eq]
  unfold lineRead sections inner flatten
  rw [R.R.frame.raw_solution (source Z).primary (source Z).extra (normalized I x) e]
  rfl

lemma averaged_entry (f : Pt I.n → ℝ) (ht : Regular (flatten R Z L hg F x)) :
    Expected (cubeLaw 32) (fun e => DT.observe (R.modular Z L hg) f
      ((R.model Z).probe Z.intervals (R.modular Z L hg) A.big h F e) x u v)
      (base A x * f x * (source Z).labeled R h x u v (flatten R Z L hg F x)) := by
  let T := R.modular Z L hg
  let D := (source Z).raw R
  have he (e : Vec 32) : (R.model Z).probe Z.intervals T A.big h F e x u v =
      (fun r => (source Z).lineRead R h x (flatten R Z L hg F x u v r) e) :=
    funext (line_formula R h Z L hg x u v · F e)
  have hdeck : Z.outputs.deck x = linear A.deck (LiftLaw.height A x) :=
    congrArg (linear A.deck) (beta_eq Z x)
  have hu (e : Vec 32) :
      DT.observe T f ((R.model Z).probe Z.intervals T A.big h F e) x u v =
        base A x * f x * (price A x u v * ((cover p w:ℝ)^(I.n+A.a) *
          avg D.inputs.support fun r =>
          if accepts R x u v r then (source Z).lineRead R h x (flatten R Z L hg F x u v r) e
          else 0)) := by
    unfold DT.observe
    rw [he,hdeck]
    change (Z.outputs.site f x * Z.setup.weight x u v 1) * _ = _
    rw [base_eq,price_eq,mul_assoc]
    rfl
  rw [show (fun e => DT.observe T f
      ((R.model Z).probe Z.intervals T A.big h F e) x u v) = _ from funext hu]
  exact Expected.mul _ (Expected.mul _ (Expected.mul _ (Expected.mean D.inputs.support
    (fun r _ => Expected.branch (accepts R x u v r)
      ((source Z).line_expect R h x (ht u v r))))))

end Segment
end DN
end FourTerm
