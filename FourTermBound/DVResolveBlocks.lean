module

public import FourTermBound.DVTargetKernel
public import FourTermBound.DVPartnerCluster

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
variable {K₀ : Vec d →ₗ[ℝ] Vec d} {M₀ : DK.Frame f}
  {P : DI.Sample.Path n J.n} {g₀ : Orbit J.n d k} {H₀ : AddSubgroup (Vec k)}


open DK
variable {R : System d f}

structure Resolution (R : System d f) (B : ℝ) where
  A : Base R
  M : Frame f
  graph : ∀ v, M.space.mem v ↔ vanishes R (A.sectionMap v,v)
  good : M.good B
  sectionBound : LowMap B A.sectionMap
  kernelBound : Param (Axes.kernel A.S) B

namespace Resolution
variable (Z : Resolution R B)

def T := Z.A.sectionMap
def K := Axes.kernel Z.A.S

lemma identifies (x : Twin d f) :
    vanishes R x ↔ inPlane Z.M Z.T Z.K x := by
  rw [Z.A.characterize,← Z.graph]
  constructor
  · rintro ⟨ha,hb⟩
    refine ⟨hb,Axes.extract Z.A.S (x.1-Z.T x.2),?_⟩
    rw [K,T,Axes.restore Z.A.S ha]
    abel
  rintro ⟨hb,u,hu⟩
  refine ⟨?_,hb⟩
  rw [hu,T,add_sub_cancel_left]
  exact Axes.inside Z.A.S u

lemma lines (Y : Line n d) (W₁ : Line n f)
    (h : ∀ x, vanishes R (Y x,W₁ x)) :
    (∀ x, Z.M.space.mem (W₁ x)) ∧
    ∃ a : Line n d, ∀ x, Y x = Z.T (W₁ x) + Z.K (a x) := by
  refine ⟨fun x => ((Z.identifies (Y x,W₁ x)).mp (h x)).1,
    Cluster.via (Axes.extract Z.A.S) (Y-Cluster.via Z.T W₁),fun x => ?_⟩
  change Y x = Z.T (W₁ x) + Axes.kernel Z.A.S
    (Axes.extract Z.A.S (Y x-Z.T (W₁ x)))
  have he : Z.A.S.space.mem (Y x-Z.T (W₁ x)) := Z.A.target (x:=(Y x,W₁ x)) (h x)
  rw [Axes.restore Z.A.S he]
  abel

lemma geometry (hl : 1 ≤ B) (hk : (k:ℝ) ≤ B) (hf : (f:ℝ) ≤ B) (hg : S₀.good B)
    (h₀ : LowLaw G B) (h₁ : LowLaw W B)
    (he : ∀ x y, vanishes R x → vanishes R y → ∀ i, i ∉ S₀.free →
        joint S₀ G W x y i = 0) : Geometry B G W S₀ Z.M Z.T Z.K :=
  ⟨hl,hk,hf,hg,Z.good,h₀,h₁,Z.sectionBound,Z.kernelBound,fun x y hx hy =>
    he x y ((Z.identifies _).mpr hx) ((Z.identifies _).mpr hy)⟩

end Resolution

end DH
end FourTerm
