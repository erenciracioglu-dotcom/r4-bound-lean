module

public import FourTermBound.DVAggregatePartners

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


open DK
variable {R : System d f}

namespace ScalarPartner
variable (a : ScalarPartner n) (u : Pt k)

def onSlope (P : DI.Sample.Path n m) := a.X.comp (motion P.1)

def formSum (G : Law d k) (x y : Twin d a.d) :=
  rowValue u (G.cross x.1 y.1) + a.W.cross x.2 y.2 0

def Isotropic (G : Law d k) (R : System d a.d) :=
  ∀ x y, vanishes R x → vanishes R y → a.formSum u G x y = 0

def residual (G : Law d k) (e v r : Twin d a.d) :=
  rowValue u (correction G e.1 v.1 r.1) + correction a.W e.2 v.2 r.2 0

/-- One paired row. Only the homogeneous terms enter in (3). -/
structure Factor (G : Law d k) (J : Box) (L : ℝ)
    (P : DI.Sample.Path n J.n) (g₀ : Orbit J.n d k) where
  R : System d a.d
  low : lowRows R L
  iso : a.Isotropic u G R
  V : DivisionPair J d a.d L
  fits : V.Fits R (direction g₀) (a.onSlope P)
  z : Pt J.n → Vec 1
  t : Pt J.n → Vec 1
  zs : Slow J L z
  tr : RationalAt L t
  zp : Pure z
  tp : Pure t
  equation : ∀ y,
    rowValue u (principal g₀ y).2 + a.Z (motion P.1 y) 0 -
      a.residual u G (V.left y) (V.fast (direction g₀) (a.onSlope P) y) (V.right y) =
        z y 0 + t y 0

def repeatValue (k : ℕ) (z : Pt n → Vec 1) (y : Pt n) : Vec k := fun _ => z y 0

lemma repeat_slow {z : Pt J.n → Vec 1} (h : Slow J L z) : Slow J L (repeatValue k z) :=
  fun y hy _ => h y hy 0

lemma repeat_rat {t : Pt n → Vec 1} (h : RationalAt L t) : RationalAt L (repeatValue k t) := by
  obtain ⟨q,hq,hb,U,hu,he⟩ := h
  exact ⟨q,hq,hb,fun y _ => U y 0,fun y => funext fun _ => congrFun (hu y) 0,
    fun p x y e _ => he p x y e 0⟩

lemma repeat_pure {z : Pt n → Vec 1} (h : Pure z) : Pure (repeatValue k z) :=
  ⟨fun _ => h.quad 0,funext fun _ => congrFun h.zero 0,fun y => funext fun _ => congrFun (h.even y) 0⟩

end ScalarPartner

end DH
end FourTerm
