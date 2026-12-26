module

public import FourTermBound.DVAxisLiteral
public import FourTermBound.DVScalarForecast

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

open Cubes Cubes.Count
variable (x : Pt I.n) (u : Pt A.small.n) (v : Pt A.large.n)

def reads (A : Chart p w U) (x : Pt I.n) := observed A (dotTable x)
def both (A : Chart p w U) (u : Pt A.small.n) (v : Pt A.large.n) :=
  Fin.append (dotTable v) (dotTable u)

lemma read_root (i : Axis A) : reads A x i (Cubes.Count.root 0) = sheetAt A i x := by
  rw [reads,observation]
  simp [Series.extract,Cubes.Count.root,Series.sign,Series.flag,ite_mul,dot_face,Subsingleton.elim (∅ : Face 0) default]

theorem price_output : outputAtoms A (reads A x) (both A u v) = (price A x u v:ℂ) := by
  have he : Series.first (both A u v) = dotTable v :=
    funext fun i => Fin.append_left _ _ _
  have hf : Series.last (both A u v) = dotTable u :=
    funext fun i => Fin.append_right _ _ _
  erw [outputAtoms,Series.joinedOutputs,he,hf]
  rw [Series.outputs_dot _ v (reads A x ∘ Sum.inl) (linear A.large.H (LiftLaw.height A x)) _ A.large.origin
    (fun i => read_root x (.inl i))]
  rw [Series.outputs_dot _ u (reads A x ∘ Sum.inr) (linear A.small.H (LiftLaw.height A x)) _ A.small.origin
    (fun i => read_root x (.inr i))]
  simp only [price]
  split_ifs <;> simp [mul_comm]

def tagAt (A : Chart p w U) (q : ℕ) (u : Pt A.small.n) (v : Pt A.large.n) : Assign A 0 q :=
  Series.congruent q (both A u v)

lemma event (e : Assign A 0 q) :
    outputAvg A J.V e (reads A x) =
    cavg J.smallPart.support fun u => cavg J.large.support fun v =>
      if tagAt A q u v = e then (price A x u v:ℂ) else 0 := by
  erw [outputAvg,Cubes.Count.split (n:=A.large.n) (m:=A.small.n),dot_average,cavg.comm J.smallPart.support]
  refine cavg.congr ?_
  intro v _
  rw [dot_average]
  apply cavg.congr
  intro u _
  change (if tagAt A q u v = e then outputAtoms A (reads A x) (both A u v) else 0) = _
  rw [price_output]

end Segment
end DN
end FourTerm
