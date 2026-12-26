module

public import FourTermBound.DVDSReturn
public import FourTermBound.DVDSJac

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Local MeasureTheory DT CX
attribute [local irreducible] K E B P T rank
namespace DS

variable {p d m k C : ℕ} {w t δ : ℝ} {I : Box} {U : Fiber I d} {S : Setup p w U m k}
    {O : Outputs S} {M : Modular O} {f : Pt I.n → ℝ}

namespace Return
variable (R : Return O) (hV : Plane.Controlled p R.V) (e : Vec 32) (h : RealSize p O.a)

def raw (R : Return O) (hV : Plane.Controlled p R.V) (e : Vec 32) : RawReal O where
  walls := hV.walls e
  det := R.V.jac
  det_cap := ⟨(R.V.jac_pos hV.nonsingular).le,hV.jac⟩
  ℓ := R.ℓ
  size := R.size
  D := R.D
  left x u := (R.left_joint e x u).choose
  middle u := (R.middle_joint u).choose

lemma left_eq (M : Modular O) (j : Fixed M) (x : Vec R.ℓ) :
    ((R.raw hV e).real h).leftAt M j x =
      R.leftAt (R.V.solve (normalized I j.1) e) e j.2.1 j.2.2.1 x :=
  (R.left_joint e x j.2.1).choose_spec j.1 j.2.2.1

lemma smallAt (M : Modular O) (he : UnitBox e) (hb : R.BoundedLeft)
    (j : Fixed M) (hj : j ∈ ((R.raw hV e).real h).used M) (x : Vec R.ℓ) (hx : UnitBox x) :
    Bounded (((R.raw hV e).real h).leftAt M j x).1 (hessianPrice p) ∧
    Bounded (((R.raw hV e).real h).leftAt M j x).2 (hessianPrice p) := by
  rw [R.left_eq]
  obtain ⟨ha,_,_,hw⟩ := mem_filter.mp hj
  obtain ⟨_,hu⟩ := mem_product.mp ha
  obtain ⟨hu,hv⟩ := mem_product.mp hu
  exact hb.small _ _ ((hV.valid e _).mp hw) he _ hu _ (mem_product.mp hv).1 x hx

def outerData (M : Modular O) (he : UnitBox e) (hb : R.BoundedLeft) :
    Outer ((R.raw hV e).real h) M where
  args j := args (S:=S) (R.V.solve (normalized I j.1) e) e j.2.1 j.2.2.1
  X := R.left.X
  Z := R.left.Z
  affine := R.left.affine
  matchX j x := congrArg Prod.fst (R.left_eq hV e h M j x)
  matchZ j x := congrArg Prod.snd (R.left_eq hV e h M j x)
  hh := hb.hh
  smallX j hj x hx := (R.smallAt hV e h M he hb j hj x hx).1
  smallZ j hj x hx := (R.smallAt hV e h M he hb j hj x hx).2

end Return
end DS
end FourTerm
