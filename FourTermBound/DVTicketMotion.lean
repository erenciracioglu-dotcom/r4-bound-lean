module

public import FourTermBound.DVTicketRule
public import FourTermBound.DVFreeRedraw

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



open CoeffRow

open FiberSum.Split.Whole
open scoped ENNReal
variable {β : Type} [Fintype β]

namespace Lottery
variable (L : Lottery A β)

open Function
attribute [local irreducible] thresholdLarge wideCase
variable (r : β) (a₀ : Fin (rank p)) (b₀ : Fin (width p))

def vary (D : Products p A.a (DS.rest p A.a)) (r : β)
    (g : Tickets A β → ℝ) (s : Tickets A β) :=
  ∑ z ∈ bigPool (A:=A) D (L.loc r) (L.size r),
    bigWeight (A:=A) D (L.loc r) (L.size r) z * g (update s r z)

theorem axis_exchange (D : Products p A.a (DS.rest p A.a)) (g : Tickets A β → ℝ) :
    (L.rule call D).apply g = (L.rule call D).apply (L.vary D r g) := by
  exact Rule.replace_draw r (fun i => bigPool (A:=A) D (L.loc i) (L.size i))
    (fun i => bigWeight (A:=A) D (L.loc i) (L.size i))
    (bigWeight_total call (L.loc r) (L.lower r)) g

def changeAt (s : Tickets A β) (r : β) (m : Mono A.total) (x : ℤ) : Tickets A β :=
  update s r (update (s r) m x)

theorem entry_exchange (hD : D.Clear) (g : Tickets A β → ℝ) :
    (L.rule call D).apply g =
    (L.rule call D).apply (fun s => (Bump.law (depth_pos call (L.lower r))).apply
      (fun x => g (changeAt s r (crossPair call A a₀ b₀) x))) := by
  refine (L.axis_exchange call r D g).trans (Eq.trans ?_ (L.axis_exchange call r D _).symm)
  refine Rule.congr _ fun s _ => ?_
  unfold vary
  simp only [changeAt,update_self,update_idem]
  exact redraw_free call hD (L.loc r) a₀ b₀ (L.lower r) (fun z => g (update s r z))

end Lottery
end LiftLaw
end DN
end FourTerm
