module

public import FourTermBound.DVReadPartner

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
    {G : Law d k}



open Signal.Selection
variable {K₀ : Vec d →ₗ[ℝ] Vec d} {T : Vec f →ₗ[ℝ] Vec d} {M₀ : DK.Frame f}
  {P : DI.Sample.Path n J.n} {g₀ : Orbit J.n d k} {H₀ : AddSubgroup (Vec k)}


open DK
variable {R : System d f}

namespace Bundle
open Block ScalarPartner
variable (a : Fin k → ScalarPartner n) (i : Fin k)

variable (H : (a i).Factor (S₀.M i) G J L P g₀)

def equations := liftRows (position a i) H.R

lemma height : lowRows (equations a i H) L := Block.low _ H.low

lemma isotropic (x y : Twin d (total a)) (hx : vanishes (equations a i H) x)
    (hy : vanishes (equations a i H) y) : joint S₀ G (W a) x y i = 0 := by
  rw [joint_at]
  exact H.iso _ _ ((Block.kernel (position a i) H.R x).mp hx)
    ((Block.kernel (position a i) H.R y).mp hy)

lemma fits :
    (extend a i H.V).Fits (equations a i H) (direction g₀) ((X a).comp (motion P.1)) := by
  intro y
  apply (Block.kernel (position a i) H.R _).mpr
  rw [fast]
  exact H.fits y

lemma equation :
    (extend a i H.V).Equation S₀ G (W a) i (direction g₀) ((X a).comp (motion P.1))
      (fun y => (principal g₀ y).2) (Z a ∘ motion P.1) L := by
  refine ⟨repeatValue k H.z,repeatValue k H.t,repeat_slow H.zs,repeat_rat H.tr,
    repeat_pure H.zp,repeat_pure H.tp,fun y => ?_⟩
  rw [Pi.sub_apply,Pi.add_apply,residual_at,left,right,fast]
  exact H.equation y

end Bundle

end DH
end FourTerm
