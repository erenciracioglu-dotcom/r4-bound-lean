module

public import FourTermBound.DVLiftPartnerRow
public import FourTermBound.DVListedPartners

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


open Pairs
variable {a : Fin k → ScalarPartner n}

theorem combine (hS : S₀.good L) (hg : LowLaw G L) (hw : ∀ i, LowLaw (a i).W L)
    (hk : ∀ z, S₀.space.mem z → z ∈ H₀)
    (ht : ∀ i, i ∉ S₀.free → Nonempty ((a i).Factor (S₀.M i) G J L P g₀)) :
    ∃ R₁, ((group (d:=d) a S₀).replaceRows R₁).Valid G L ∧
      ((group a S₀).replaceRows R₁).Matched G H₀ J L P g₀ := by
  let H := fun i hi => Classical.choice (ht i hi)
  let R₁ : Fin k → System d (total a) :=
    fun i => if hi : i ∉ S₀.free then equations a i (H i hi) else ∅
  have hr (i) (hi : i ∉ S₀.free) : R₁ i = equations a i (H i hi) := dite_eq_left hi
  refine ⟨R₁,⟨hS,hg,W_low a hw,?_,?_⟩,hk,?_⟩
  · intro i hi
    change lowRows (R₁ i) L
    rw [hr i hi]
    exact height a i (H i hi)
  · intro i hi x y
    change vanishes (R₁ i) x → vanishes (R₁ i) y → _
    rw [hr i hi]
    exact isotropic a i (H i hi) x y
  intro i hi
  refine ⟨extend a i (H i hi).V,?_,equation a i (H i hi)⟩
  change (extend a i (H i hi).V).Fits (R₁ i) (direction g₀) ((X a).comp (motion P.1))
  rw [hr i hi]
  exact fits a i (H i hi)

lemma cover {a : Fin A.k → ScalarPartner n} {S : Frame A.k}
    {g : Orbit J.n A.d A.k} {D : DJ.Expansion A.F (b^2)}
    (hs : S.good L) (hg : LowLaw A.F.G L) (hw : ∀ i, LowLaw (a i).W L)
    (he : exp (-b) ≤ A.score (whole J) (w ∘ site P) g)
    (hk : ∀ z, S.space.mem z → z ∈ Signal.hidden D J.sites (w ∘ site P) g.X g.Z)
    (ht : ∀ i, i ∉ S.free → Nonempty ((a i).Factor (S.M i) A.F.G J L P g)) :
    flexible J b L A w (group a S) P := by
  obtain ⟨R₁,hv,hm⟩ := combine hs hg hw hk ht
  exact ⟨R₁,hv,g,D,he,hm⟩

end Bundle

end DH
end FourTerm
