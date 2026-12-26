module

public import FourTermBound.DVScalarPartner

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

def extend (V : DivisionPair J d (a i).d L) : DivisionPair J d (total a) L where
  e := V.e
  r := V.r
  E := extendLine (position a i) V.E
  D := extendLine (position a i) V.D
  es := V.es
  rr := V.rr
  Es := extend_slow _ V.Es
  Dr := extend_rat _ V.Dr

variable (V : DivisionPair J d (a i).d L)

lemma left (y : Pt J.n) :
    Block.project (position a i) ((extend a i V).left y) = V.left y :=
  Prod.ext rfl (extend_read _ V.E y)

lemma right (y : Pt J.n) :
    Block.project (position a i) ((extend a i V).right y) = V.right y :=
  Prod.ext rfl (extend_read _ V.D y)

lemma fast (Y : Line J.n d) (P : DI.Sample.Path n J.n) (y : Pt J.n) :
    Block.project (position a i) ((extend a i V).fast Y ((X a).comp (motion P.1)) y) =
    V.fast Y ((a i).onSlope P) y := by
  refine Prod.ext rfl (funext fun j => ?_)
  have hx := congrFun (X_at a i (motion P.1 y)) j
  have he := congrFun (extend_read (position a i) V.E y) j
  have hr := congrFun (extend_read (position a i) V.D y) j
  simp only [Block.read] at hx he hr
  simp only [DivisionPair.fast,Block.project,Block.read,extend,Pi.sub_apply,AddMonoidHom.comp_apply,
    ScalarPartner.onSlope,hx,he,hr]

lemma joint_at (S : Frame k) (G : Law d k) (x y : Twin d (total a)) :
    joint S G (W a) x y i = (a i).formSum (S.M i) G (Block.project (position a i) x)
      (Block.project (position a i) y) := by
  rw [joint,Pi.add_apply,W_at]
  rfl

lemma read_add (e : Fin f ↪ Fin l) (x y : Vec l) :
    Block.read e (x+y) = Block.read e x + Block.read e y := rfl

lemma residual_at (S : Frame k) (G : Law d k) (x y r : Twin d (total a)) :
    pairCorrection S G (W a) x y r i = (a i).residual (S.M i) G
      (Block.project (position a i) x) (Block.project (position a i) y) (Block.project (position a i) r) := by
  unfold pairCorrection ScalarPartner.residual
  rw [Pi.add_apply]
  congr 1
  rw [correction,correction,Pi.add_apply,Pi.add_apply,W_at,W_at]
  rfl

end Bundle

end DH
end FourTerm
