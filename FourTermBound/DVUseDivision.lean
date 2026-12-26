module

public import FourTermBound.DVPartnerFits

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
variable {C : Cluster n A.d A.k f} (hC : C.Valid A.F.G L)
  (D₀ : Division C.M C.X) {P : DI.Sample.Path n J.n}

def available (J : Box) (b L : ℝ) (A : DI.Item) (w : Pt n → ℝ)
    (C : Cluster n A.d A.k f) (P : DI.Sample.Path n J.n) :=
  ∃ (g₀ : Orbit J.n A.d A.k) (D : DJ.Expansion A.F (b^2)),
    exp (-b) ≤ A.score (whole J) (w ∘ site P) g₀ ∧
    Nonempty (C.Common A.F.G (Signal.hidden D J.sites (w ∘ site P) g₀.X g₀.Z) J L P g₀)

include hC in
lemma use_division (s : Sides J N) (h : L ≤ B) (hp : Cheap D₀ J B P)
    (hn : 12*B ≤ log N) (hb : 16*B ≤ joinedCost b) (hs : available J b L A w C P) :
    hasRows J b (joinedCost b) A w (Common.v₀ D₀) C.S (C.center D₀) C.K P := by
  obtain ⟨g₀,D,hg,⟨V⟩⟩ := hs
  exact ⟨g₀,D,hg,V.correct hC D₀ h hp hb (V.fits hC D₀ s h hp hn)⟩

def commonCost (b : ℝ) := b^3600
def divisionCost (b : ℝ) := b^6000

lemma division_room (hr : Ranges I J N U b) : commonCost b ≤ divisionCost b ∧
    12*divisionCost b ≤ log N ∧ 16*divisionCost b ≤ joinedCost b := by
  have hb := hr.large
  have h : 1 ≤ b := by linarith only [hb]
  have hu : divisionCost b ≤ b*divisionCost b := le_mul_of_one_le_left
    (by unfold divisionCost; positivity) h
  have h₀ : 10000*(b*divisionCost b) ≤ joinedCost b :=
    factor_cost (i:=6000) (j:=6600) hb (by decide)
  have h₁ : joinedCost b ≤ log N :=
    (pow_le_pow_right₀ h (by decide : 6600 ≤ 200000)).trans hr.length
  have h₂ : 0 ≤ divisionCost b := by unfold divisionCost; positivity
  exact ⟨pow_le_pow_right₀ h (by decide),by linarith only [hu,h₀,h₁,h₂],
    by linarith only [hu,h₀,h₂]⟩

end Cluster

end DH
end FourTerm
