module

public import FourTermBound.DVPartnerProject
public import FourTermBound.DVPartnerPrice
public import FourTermBound.DVRowBudget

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
variable {C : Cluster n d k f}
  (hC : C.Valid F.G L) (D₀ : Division C.M C.X)
  (V : C.Common F.G H₀ J L P g₀) {H₁ : ℝ}

open Common
include hC in
lemma fixed (hL : L ≤ H₁) : FixedRows F H₁ (v₀ D₀) C.S (C.center D₀) C.K := by
  refine ⟨hC.dim.trans hL,fun i j => (hC.good i j).trans (exp_monotone hL),
    center_pure D₀,hC.param.raise hL,fun u v => hC.iso u v,?_⟩
  intro u x
  exact hC.commutes u (D₀.mem x)

include hC in
lemma Common.correct (h : L ≤ B) (hp : Cheap D₀ J B P)
    (hB : 16*B ≤ H₁) (ha : V.Fits D₀) :
    Nonempty (RowData F H₀ J H₁ (v₀ D₀) C.S (C.center D₀) C.K P g₀) := by
  obtain ⟨q,hq,hd,hr,ht⟩ := (V.rat_right hC D₀ h hp).together (V.rat_error hC D₀ h hp)
  have hs := hC.level
  have h₀ := (V.slow_left hC D₀ h hp).raise (show 4*B ≤ H₁ by linarith only [hs,h,hB])
  have hz := (V.slow_error hC D₀ h hp).raise (show 9*B ≤ H₁ by linarith only [hs,h,hB])
  exact ⟨{
    e := V.e' D₀
    r₀ := V.r' D₀
    a := V.a
    E := V.eZ D₀
    R := V.rZ D₀
    smooth := V.pure_eZ D₀
    rational := V.pure_rZ D₀
    bound := fun y hy => ⟨h₀ y hy,hz y hy⟩
    q := q
    positive := hq
    denom := hd.trans (exp_monotone (by linarith only [hs,h,hB]))
    rx := hr
    rz := ht
    kernel := V.kernel
    horiz := V.target D₀
    rows := V.project hC D₀ ha
  }⟩

end Cluster

end DH
end FourTerm
