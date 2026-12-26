module

public import FourTermBound.DVPartnerPlane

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


variable (C : Geometry L G W S₀ M₀ T K₀)

variable {A₀ B₀ : Line J.n d} {A₁ B₁ : Line J.n f}
  {s t : ℝ}

def bothCross (S₀ : DK.Frame k) (G : Law d k) (W : Law f k)
    (A₀ : Line m d) (A₁ : Line m f) (B₀ : Line m d) (B₁ : Line m f) (y : Pt m) :=
  joint S₀ G W (A₀ y,A₁ y) (B₀ y,B₁ y)

lemma both_pure : Pure (bothCross S₀ G W A₀ A₁ B₀ B₁) :=
  ((Pure.cross G A₀ B₀).through (rowsMap S₀)).add (Pure.cross W A₁ B₁)

lemma both_rat (h₀ : RationalAt s A₀) (h₁ : RationalAt s A₁)
    (h₂ : RationalAt t B₀) (h₃ : RationalAt t B₁) :
    RationalAt (s+t+(s+t)) (bothCross S₀ G W A₀ A₁ B₀ B₁) :=
  ((h₀.cross h₂ G).rows S₀).add (h₁.cross h₃ W)

include C in
lemma Geometry.slow (h₀ : Slow J s A₀) (h₁ : Slow J s A₁)
    (h₂ : Slow J t B₀) (h₃ : Slow J t B₁) :
    Slow J (L+(L+(L+s+t))+1) (bothCross S₀ G W A₀ A₁ B₀ B₁) :=
  ((h₀.cross h₂ C.target).rows C.dim C.good).add (h₁.cross h₃ C.partner)
    le_rfl (by linarith only [C.level])

end DH
end FourTerm
