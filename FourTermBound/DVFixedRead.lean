module

public import FourTermBound.DVPreparedList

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

variable (Z : Window A) (L : Right Z) (hg : R.Good) (G : Factors Z.outputs)
  (a₁ : Pt I.n → ℝ) (M : Finset (Pt I.n → ℝ))
  {β : Type} (s : Finset β) (V : β → Segment A b) (c : β → Pt I.n → ℝ)


def constantFactor {n d k : ℕ} (g : Vec d × Vec k) : Factor n d k where
  X i := ⟨g.1 i,0,0,fun _ _ => rfl⟩
  Z j := ⟨g.2 j,0,0,fun _ _ => rfl⟩
  affine _ := rfl

lemma eval_constant {n d k : ℕ} (g : Vec d × Vec k) (x : Vec n) :
    (constantFactor g).eval x = g := by
  ext <;> simp [constantFactor,Factor.eval,values,Form.eval]

def flatRight : Right Z where
  q := 1
  pos := by decide
  cap := by
    rw [Nat.cast_one,DS.leftPrice]
    have hx : 0 ≤ budget p w := by linarith only [budget_ge p w,A.big]
    exact one_le_exp (pow_nonneg (pow_nonneg hx _) _)
  X _ := ⟨0,0⟩
  Y _ := ⟨⟨0,0⟩,0⟩

variable (g : Vec Z.item.d × Vec Z.item.k)
def fixedFactors : Factors Z.outputs := ⟨constantFactor 0,constantFactor g⟩

lemma fixed_limited : (fixedFactors Z g).limited Z.intervals := by
  intro s e x _ _ _ u _ v _
  simp only [Factors.value,fixedFactors,eval_constant]
  constructor <;> intro i <;> simp [DS.leftPrice,(exp_pos _).le]

lemma fixed_value (i : Pt I.n) (s : Vec I.n) (e : Vec 32)
    (t : Vec (rest p A.a)) (r : Pt A.longs) (u : Pt A.small.n) (v : Pt A.large.n) :
    (fixedFactors Z g).read (R.modular Z (flatRight Z) hg) i s e t r u v = Z.item.F.read g := by
  have he : DQ.pair 1 ((R.system Z (flatRight Z)).horiz r u v)
      ((R.system Z (flatRight Z)).central r u v) = 0 := by
    ext <;> simp [DQ.pair,DQ.frac,DQ.System.horiz,DQ.System.central,Drawn.system,
      flatRight,DQ.Line.eval,DQ.Quadric.eval]
  unfold Factors.read Factors.value
  simp only [fixedFactors,eval_constant]
  change Z.item.F.read (Z.item.F.G.prod (Z.item.F.G.prod 0 g)
    (DQ.pair 1 ((R.system Z (flatRight Z)).horiz r u v)
      ((R.system Z (flatRight Z)).central r u v))) = _
  rw [he,Law.prod_zero]
  have hu : Z.item.F.G.prod 0 g = g := by
    ext <;> simp [Law.prod,Law.cross]
  rw [hu]

lemma same_packing {b' : ℝ} (V : Segment A b') (he : J.V = V.V) :
    J.Packing ({()} : Finset Unit) (fun _ => V) := by
  cases J; cases V; simp only at he; subst_vars
  refine ⟨fun _ _ => le_refl _,fun _ _ => ⟨?_,?_,?_⟩,?_,?_⟩
  · exact fun _ h => h
  · exact fun _ h => h
  · exact fun _ h => h
  · exact fun _ _ _ _ _ h => h
  exact fun _ _ _ _ _ _ _ _ _ _ _ _ => Subsingleton.elim _ _

lemma entire (hb : B p ≤ b) : (source Z).Packing ({()} : Finset Unit)
    (fun _ => raiseTo Z hb) := (source Z).same_packing (raiseTo Z hb) rfl

end Segment
end DN
end FourTerm
