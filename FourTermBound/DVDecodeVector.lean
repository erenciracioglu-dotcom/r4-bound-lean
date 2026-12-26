module

public import FourTermBound.DVDecodeCode
public import FourTermBound.DVChangeRows
public import FourTermBound.DVExtensionRows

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

namespace LiftLaw
open Cubes Cubes.Count FiberSum FiberSum.Split Matrix
variable (call : Call p C δ w t I f U) {j : ℕ}
  {D : Products p A.a (DS.rest p A.a)} {hj : j ≤ 3} {X : Table A.total j}
  {x : LongTable A j} {y : ActualTable A j} {V : Progressions A.total}

variable {Z Z' : Table I.n j} {r : ℝ}

variable {q : ℕ} {e : Assign A j q} {m₀ : Assign A j (modulus x)}
  {Φ : Table A.total j → A.Coeff → ℝ} {g : Face j → Pt I.n → ℂ}

variable {y₀ : ActualTable A j}


variable {i : Fin A.a} {Y : ℝ}

open MeasureTheory
open scoped ENNReal
open DL DL.Code FiberSum.Split.Whole
variable {γ σ χ : Type} [Fintype γ] [DecidableEq γ] 
  {u : Inputs A} {L : A.Coeff}

variable {β : Type} [Fintype β]

namespace Presentation
variable {J : Presentation A γ (Tickets A β)}

namespace CoordinateData
variable {G : J.Geometry (Sheets A β)} (H : CoordinateData G)

open CoeffRow Cover
variable {a₀ : Axis A → ℤ} {x₀ : Pt I.n} {m₀' : Pt A.a}

def integerArg (m : Pt A.a) (a : Axis A → ℤ) : Pt d :=
  G.code.unroll (m ∘ J.loc)
    (Sum.elim (m ∘ H.large.loc) (Sum.elim (fun _ => 0) a))

lemma integer_mod {m m' : Pt A.a} (hm : Matches q m m') (a : Axis A → ℤ) :
    Matches q (H.integerArg m a) (H.integerArg m' a) := by
  apply G.code.unroll_mod (fun i => hm (J.loc i))
  rintro (i|i|i)
  · exact hm (H.large.loc i)
  · exact dvd_zero _
  simp

lemma integer_agrees {z : Pt d} (hm : ∀ i, readRow (A.deck i) z = m₀' i)
    (ho : ∀ i, readRow (A.O i) z = 0)
    (ha : ∀ i, readRow (dual A i) z = a₀ i) :
    H.integerArg m₀' a₀ = z := by
  apply G.code.unroll_of
  · intro i
    rw [G.deck]
    exact hm _
  intro i
  rw [H.sheets]
  rcases i with i|i|i
  · exact hm _
  · exact ho _
  exact ha _

def largeVector (u : Vec A.a) (a : Axis A → ℤ) : Sheets A β → ℝ :=
  Sum.elim (fun i => H.large.size i * u (H.large.loc i))
    (Sum.elim (fun _ => 0) (lift a))

def realArg (u : Vec A.a) (a : Axis A → ℤ) : Vec d :=
  fun k => (J.axes.embed (u ∘ J.loc) k + G.code.extra (H.largeVector u a) k) /
    chartWidth (B p) w

lemma largeVector_sub {u u' : Vec A.a} (a : Axis A → ℤ) {r : ℝ} (hr : 0 ≤ r)
    (he : ∀ i, |u i-u' i| ≤ r) (i : Sheets A β) :
    |(H.largeVector u a - H.largeVector u' a) i| ≤ H.sheetScale i * r := by
  rw [Pi.sub_apply]
  rcases i with i|i|i
  · change |H.large.size i * u (H.large.loc i)-H.large.size i * u' (H.large.loc i)| ≤
      H.large.size i * r
    rw [← mul_sub,abs_mul,abs_of_pos (H.large.size_pos _)]
    exact mul_le_mul_of_nonneg_left (he _) (H.large.size_pos _).le
  · simp [largeVector,sheetScale]
  simp only [largeVector,sheetScale,Sum.elim_inr,sub_self,abs_zero]
  exact mul_nonneg (scale_nn A _) hr

end CoordinateData
end Presentation
end LiftLaw
end DN
end FourTerm
