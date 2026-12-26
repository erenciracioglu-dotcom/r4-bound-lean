module

public import FourTermBound.DVMockMean
public import FourTermBound.DVTicketMotion
public import FourTermBound.DVUniformSwap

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

open Geometry
variable {s : Tickets A β} {h : Mono A.total × γ → ℤ}
  (hc : H.Columns)

variable {L' : A.Coeff}

variable (hd : H.Rows)

open Function Sheet
variable (a₀ : Fin (rank p)) (b₀ : Fin (width p))

include call

lemma cross_iff {a₁ : Fin (rank p)} {b₁ : Fin (width p)} :
    crossPair call A a₀ b₀ = crossPair call A a₁ b₁ ↔ a₀ = a₁ ∧ b₀ = b₁ := by
  refine ⟨cross_inj call A a₀ b₀,?_⟩
  rintro ⟨rfl,rfl⟩
  rfl

lemma left_refresh (s : Tickets A β) (u : Mono A.total × γ → ZMod q) (r : γ) (x : ZMod q) :
    H.mock call s (update u (crossPair call A a₀ b₀,r) x) =
    put (H.mock call s u) (H.indexEquiv (.inl r),a₀,b₀) x := by
  funext i j k
  obtain ⟨a,rfl⟩ := H.indexEquiv.surjective i
  rcases a with a|a
  · simp only [mock,Equiv.symm_apply_apply,Sum.elim_inl,put,Prod.mk.injEq,H.indexEquiv.injective.eq_iff,Sum.inl.injEq,
      Function.update_apply,cross_iff]
    by_cases ha : a = r <;> simp [ha]
  simp [mock,put,H.indexEquiv.injective.eq_iff]

lemma right_refresh (s : Tickets A β) (u : Mono A.total × γ → ZMod q) (r : β) (x : ℤ) :
    H.mock call (Lottery.changeAt s r (crossPair call A a₀ b₀) x) u =
    put (H.mock call s u) (H.indexEquiv (.inr r),a₀,b₀) x := by
  funext i j k
  obtain ⟨a,rfl⟩ := H.indexEquiv.surjective i
  rcases a with a|a
  · simp [mock,put,H.indexEquiv.injective.eq_iff]
  by_cases hr : a = r
  · subst a
    simp [mock,put,Lottery.changeAt,Function.update_apply,cross_iff,apply_ite (fun z : ℤ => (z:ZMod q))]
  simp [mock,put,Lottery.changeAt,hr,H.indexEquiv.injective.eq_iff]

end CoordinateData
end Presentation
end LiftLaw
end DN
end FourTerm
