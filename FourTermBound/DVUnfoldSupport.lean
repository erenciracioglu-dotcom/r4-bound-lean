module

public import FourTermBound.DVChartPacket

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

open Geometry
variable (a' : Axis A → ℤ) (v : Vec d)

variable (R : Pt A.a → Vec A.a → ℝ)

def Narrow :=
  ∀ m x l, R m (Reindex.join H.ordering x (scaled H.large.size l)) ≠ 0 →
    ∀ k, |G.code.displacement x (pieces A a' l) k| ≤ chartWidth (B p) w / 10

variable {v R a'} {u₁ : Pt A.a} {t₁ : γ → ℝ}

lemma packet_inner (hs : H.Narrow a' R) (hv : U.W.mem v)
    (hn : marked G a' v) (hr : R (H.modPart v) (H.realPart v) ≠ 0) (k) :
    |v k - near v k| ≤ chartWidth (B p) w / 10 := by
  have hh := hs (H.modPart v) (J.axes.coords (v - lift (near v))) (gridPart G v) hr k
  unfold marked at hn
  rw [hn,G.code.residual_identity hv] at hh
  exact hh

def term (H : CoordinateData G) (a' : Axis A → ℤ) (v : Vec d)
    (R : Pt A.a → Vec A.a → ℝ) (u : Pt A.a) (t : γ → ℝ) (l : β → ℤ) (h : γ → ℤ) :=
  R (Reindex.join H.ordering (Reindex.first H.ordering u - h) l)
    (Reindex.join H.ordering (J.M.mulVec (t+lift h) + aligns G a' v l) (scaled H.large.size l))

def offsetDeck (u : Pt A.a) (z : Vec d) :=
  G.code.label (near z) + Reindex.first H.ordering u

include call in
lemma isolate (hs : H.Narrow a' R) (hv : U.W.mem v)
    {l : β → ℤ} {h : γ → ℤ} (ht : H.term a' v R u₁ t₁ l h ≠ 0) :
    marked G a' (H.placed v u₁ t₁) ∧ l = gridPart G (H.placed v u₁ t₁) ∧
      h = H.offsetDeck u₁ (H.placed v u₁ t₁) := by
  have hb : chartWidth (B p) w / 10 < 1/2 := by linarith only [call.dm_prices.small]
  have hd := hs _ _ _ ht
  obtain ⟨he,hg,_⟩ := G.code.identify (H.placement v u₁ t₁ hv) hb
    (H.locate a' v u₁ t₁ l h) hd
  have hl : l = gridPart G (H.placed v u₁ t₁) := funext fun i => congrFun he (.inl i)
  exact ⟨by unfold marked; rw [← hl]; exact he,hl,sub_eq_iff_eq_add.mp hg⟩

lemma central_term (hm : marked G a' (H.placed v u₁ t₁)) :
    H.term a' v R u₁ t₁ (gridPart G (H.placed v u₁ t₁)) (H.offsetDeck u₁ (H.placed v u₁ t₁)) =
      R (H.modPart (H.placed v u₁ t₁)) (H.realPart (H.placed v u₁ t₁)) := by
  let z := H.placed v u₁ t₁
  have he := H.locate a' v u₁ t₁ (gridPart G z) (H.offsetDeck u₁ z)
  unfold marked at hm
  change pieces A a' (gridPart G z) = G.code.digit (near z) at hm
  change G.code.base z _ _ = _ at he
  rw [hm,offsetDeck,add_sub_cancel_right,G.code.base_identity] at he
  have hh : Reindex.first H.ordering u₁ - H.offsetDeck u₁ z = -G.code.label (near z) := by
    unfold offsetDeck
    abel
  unfold term
  rw [hh,offsetDeck,← he]
  rfl
end CoordinateData
end Presentation
end LiftLaw
end DN
end FourTerm
