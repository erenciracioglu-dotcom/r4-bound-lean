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

namespace Common

def Fits :=
  (∀ y, C.M.space.mem (V.a₁ D₀ y)) ∧ (∀ y, C.M.space.mem (V.c₁ D₀ y))

lemma first (y : Pt J.n) :
    (V.e y,V.E y) + (C.T (V.a₁ D₀ y),V.a₁ D₀ y) =
      (V.e' D₀ y,D₀.E (motion P.1 y)) := by
  refine Prod.ext rfl ?_
  simp only [Prod.snd_add,a₁,AddMonoidHom.sub_apply,
    AddMonoidHom.comp_apply]
  abel

lemma last (y : Pt J.n) :
    (V.r₀ y,V.R y) + (C.T (V.c₁ D₀ y),V.c₁ D₀ y) =
      (V.r' D₀ y,D₀.R (motion P.1 y)) := by
  refine Prod.ext rfl ?_
  simp only [Prod.snd_add,c₁,AddMonoidHom.sub_apply,
    AddMonoidHom.comp_apply]
  abel

include hC in
lemma project (ha : V.Fits D₀) (y : Pt J.n) (i : Fin k) (hi : i ∉ C.S.free) :
    rowValue (C.S.M i) ((principal g₀ y).2 -
      correction G (V.e' D₀ y) (remaining (v₀ D₀) P C.K V.a y) (V.r' D₀ y)) =
      V.eZ D₀ y i + C.center D₀ (motion P.1 y) i + V.rZ D₀ y i := by
  have hx := inPlane.lift (T:=C.T) (K₀:=C.K) (ha.1 y)
  have hz := inPlane.lift (T:=C.T) (K₀:=C.K) (ha.2 y)
  have hu := V.old_mem y
  let a := (C.T (V.a₁ D₀ y), V.a₁ D₀ y)
  let c := (C.T (V.c₁ D₀ y), V.c₁ D₀ y)
  have he := shifted_residual (e:=(V.e y,V.E y)) (r:=(V.r₀ y,V.R y))
    (u:=V.old y) (a:=a) (c:=c) (x:=(principal g₀ y).2)
    (z:=C.Z (motion P.1 y)) (E:=V.z y) (D:=V.t y)
    (hC.null a (V.old y) hx hu i hi) (hC.null (V.old y) c hu hz i hi)
    (hC.null a c hx hz i hi) (V.rows y i hi)
  dsimp only [a,c] at he
  rw [V.first D₀ y,V.difference D₀ y,V.last D₀ y] at he
  have hr := projection (e:=(V.e' D₀ y,D₀.E (motion P.1 y)))
    (r:=(V.r' D₀ y,D₀.R (motion P.1 y)))
    (u:=(remaining (v₀ D₀) P C.K V.a y,complement C.X D₀.E D₀.R (motion P.1 y)))
    (E:=V.eZ D₀ y) (D:=V.rZ D₀ y) he
  exact hr

end Common

end Cluster

end DH
end FourTerm
