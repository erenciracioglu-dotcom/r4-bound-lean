module

public import FourTermBound.DVClassified

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DL
open Grid Smoothing Local FiberSum.Cover DN.LiftLaw
attribute [local irreducible] K E B P T rank
variable {χ : Type} {p C d r k o a l : ℕ} {w t δ : ℝ} {I : Box}
  {f : Pt I.n → ℝ} {U : Fiber I d} {W : Kernel d}


namespace Classified
variable (R : Classified p w U.W r k o a l) (call : Call p C δ w t I f U)
local notation "v" => chartWidth (B p) w
open DT


def large := R.base.group call (fun i : Fin a => .inr (.inr (.inl i)))
  (fun i => (R.usable (.inl i)).1) (fun i => (R.usable (.inl i)).2)
def small := R.base.group call (fun i : Fin l => .inr (.inr (.inr i)))
  (fun i => (R.usable (.inr i)).1) (fun i => (R.usable (.inr i)).2)

lemma size_left (i : Fin a) :
    (R.large call).N i ^ 2 = R.base.σ (.inr (.inr (.inl i))) :=
  sq_sqrt (R.base.positive _).le
lemma size_right (i : Fin l) :
    (R.small call).N i ^ 2 = R.base.σ (.inr (.inr (.inr i))) :=
  sq_sqrt (R.base.positive _).le

include R in
lemma dim : Fintype.card (Fin r) + Fintype.card (Classes k o a l) = d := by
  rw [Fintype.card_fin]
  exact R.base.dim

include R in
lemma dims : r+k+o+a+l = d := by
  have h := R.base.dim
  simp only [Classes,Fintype.card_sum,Fintype.card_fin] at h
  omega

def chart : DN.Chart p w U where
  big := call.forecast.large
  b := 0
  center := Reduced.zero
  μ := Packing.volumeFactor R.base.M R.base.σ
  large := R.large call
  small := R.small call
  above i := (R.up i).trans_eq (R.size_left call i).symm
  below i := (R.size_right call i).trans_le (R.down i)
  a := r+k
  o := o
  dims := R.dims
  row := R.row
  deck := R.deck
  O i := R.base.code.sheet (.inr (.inl i))
  e i := DN.coordinate v (R.base.code.sheet (.inr (.inl i))) (R.base.σ (.inr (.inl i)))
  N i := R.base.σ (.inr (.inl i))
  norm := R.norm call
  omitted i := ⟨R.base.positive _,(R.omitAxis i).le⟩
  loc x _ _ i := (R.base.normal call (.inr (.inl i))).coordinates call
    R.base.pos (H:=fun j => R.base.code.sheet (.inr (.inl j)))
    (S:=fun j => R.base.σ (.inr (.inl j))) i rfl rfl ⟨0,Reduced.zero⟩ x
  lip i := R.sheet_lip call (.inr (.inl i))
  col := R.col
  bounded := R.bounded call
  inverse := R.inverse
  lifts := R.lifts call
  mass := (Packing.prepared call R.base.bound R.base.det R.dim).2.1
  upper := (Packing.prepared call R.base.bound R.base.det R.dim).2.2 0 Reduced.zero

theorem all_upper : (R.chart call).AllUpper := fun y =>
  (Packing.prepared call R.base.bound R.base.det R.dim).2.2 y.val y.property

theorem lower : exp (-(budget p w^6)) ≤ (R.chart call).μ :=
  (Packing.prepared call R.base.bound R.base.det R.dim).1

end Classified
end DL
end FourTerm
