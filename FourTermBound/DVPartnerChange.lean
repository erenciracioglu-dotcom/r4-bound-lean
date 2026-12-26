module

public import FourTermBound.DVPartnerCluster
public import FourTermBound.DVBothCross
public import FourTermBound.DVFixedRows

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DI.Sample DN DN.Menu DN.Parts DQ
namespace DH
variable {I J : Box} {m n d k q M N D : ℕ} {b H r c : ℝ}
    {F : Test d k} {A : DI.Item} {P : DI.Sample.Path n m} {S : Progressions m}
    {U : Fin I.n → ℕ} {w : Pt n → ℝ}

variable {f l p : ℕ} {L B : ℝ} {S₀ : DK.Frame k}
    {G : Law d k} {W : Law f k}



open Signal.Selection
variable {K₀ : Vec d →ₗ[ℝ] Vec d} {T : Vec f →ₗ[ℝ] Vec d} {M₀ : DK.Frame f}
  {P : DI.Sample.Path n J.n} {g₀ : Orbit J.n d k} {H₀ : AddSubgroup (Vec k)}


namespace Cluster
variable {C : Cluster n d k f} (hC : C.Valid G L)
  (D₀ : Division C.M C.X) (V : C.Common G H₀ J L P g₀)

namespace Common

def a₁ := D₀.E.comp (motion P.1) - V.E
def c₁ := D₀.R.comp (motion P.1) - V.R

def v₀ := via C.T (complement C.X D₀.E D₀.R)

def e' := V.e + via C.T (V.a₁ D₀)
def r' := V.r₀ + via C.T (V.c₁ D₀)

def eZ := fun y => V.z y - bothCross C.S G C.W (via C.T (V.a₁ D₀)) (V.a₁ D₀) V.e V.E y
def rZ := fun y => V.t y - bothCross C.S G C.W V.r₀ V.R (via C.T (V.c₁ D₀)) (V.c₁ D₀) y

lemma pure_eZ : Pure (V.eZ D₀) := V.zp.sub both_pure
lemma pure_rZ : Pure (V.rZ D₀) := V.tp.sub both_pure

def old (y : Pt J.n) := middle C.T C.K (C.onSlope P) V.E V.R V.a y

lemma old_mem (y : Pt J.n) : inPlane C.M C.T C.K (V.old y) :=
  ⟨V.fast y,V.a y,rfl⟩

lemma difference (y : Pt J.n) :
    V.old y - (C.T (V.a₁ D₀ y),V.a₁ D₀ y) - (C.T (V.c₁ D₀ y),V.c₁ D₀ y) =
      (remaining (v₀ D₀) P C.K V.a y,complement C.X D₀.E D₀.R (motion P.1 y)) := by
  simp only [old,middle,complement,onSlope,via,remaining,a₁,c₁,v₀,Prod.mk_sub_mk,
    AddMonoidHom.add_apply,AddMonoidHom.sub_apply,AddMonoidHom.comp_apply,
    LinearMap.toAddMonoidHom_coe,map_sub]
  exact Prod.ext (by dsimp only; abel) (by dsimp only; abel)

lemma target (y : Pt J.n) :
    direction g₀ y = V.e' D₀ y + remaining (v₀ D₀) P C.K V.a y + V.r' D₀ y := by
  have h := congrArg Prod.fst (V.difference D₀ y)
  simp only [Prod.fst_sub] at h
  rw [← h,V.hor]
  simp only [old,e',r',via,AddMonoidHom.add_apply,AddMonoidHom.comp_apply,
    LinearMap.toAddMonoidHom_coe]
  abel

end Common

end Cluster

end DH
end FourTerm
