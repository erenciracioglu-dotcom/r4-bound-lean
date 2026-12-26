module

public import FourTermBound.DVPartnerChange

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

structure Cheap {X : Line n f} (D₀ : Division M₀ X) (J : Box) (B : ℝ)
    (P : DI.Sample.Path n J.n) : Prop where
  slow : Slow J B (D₀.E.comp (motion P.1))
  rat : RationalAt B (D₀.R.comp (motion P.1))

namespace Common
variable (h : L ≤ B) (hp : Cheap D₀ J B P)

include hC h hp

lemma slow_aux :
    Slow J (3*B) (via C.T (V.a₁ D₀)) ∧ Slow J (3*B) (V.a₁ D₀) := by
  have he : Slow J (B+1) (V.a₁ D₀) :=
    hp.slow.sub V.Es le_rfl h
  exact ⟨(he.through hC.sectionMap).raise (by linarith only [h,hC.level]),
    he.raise (by linarith only [h,hC.level])⟩

lemma rat_aux :
    RationalAt (3*B) (via C.T (V.c₁ D₀)) ∧ RationalAt (3*B) (V.c₁ D₀) := by
  have he : RationalAt (B+L) (V.c₁ D₀) := hp.rat.sub V.Rr
  exact ⟨(he.through hC.sectionMap).raise (by linarith only [h,hC.level]),
    he.raise (by linarith only [h,hC.level])⟩

lemma slow_left : Slow J (4*B) (V.e' D₀) := by
  have he := (V.slow_aux hC D₀ h hp).1
  exact (V.es.add he (by linarith only [h,hC.level]) le_rfl).raise
    (by linarith only [h,hC.level])

lemma rat_right : RationalAt (4*B) (V.r' D₀) :=
  (V.rr.add (V.rat_aux hC D₀ h hp).1).raise (by linarith only [h])

lemma slow_error : Slow J (9*B) (V.eZ D₀) := by
  obtain ⟨h₀,h₁⟩ := V.slow_aux hC D₀ h hp
  have he := hC.slow h₀ h₁ V.es V.Es
  exact (V.zs.sub he (by linarith only [h,hC.level]) le_rfl).raise
    (by linarith only [h,hC.level])

lemma rat_error : RationalAt (9*B) (V.rZ D₀) := by
  obtain ⟨h₀,h₁⟩ := V.rat_aux hC D₀ h hp
  have he := both_rat (S₀:=C.S) (G:=G) (W:=C.W) V.rr V.Rr h₀ h₁
  exact (V.tr.sub he).raise (by linarith only [h])

end Common

end Cluster

end DH
end FourTerm
