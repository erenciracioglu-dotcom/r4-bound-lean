module

public import FourTermBound.DVResolveBlocks
public import FourTermBound.DVProjectionRows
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


open DK
variable {R : System d f}

namespace Resolution

def cost (d : ℕ) (L : ℝ) := (12*(d:ℝ)+9)*L

theorem build (hl : 1 ≤ L) (hd : (d:ℝ) ≤ L) (hf : (f:ℝ) ≤ L)
    (h : lowRows R L) (he : cost d L ≤ B) : Nonempty (Resolution R B) := by
  obtain ⟨A⟩ := Base.build R
  have ht := A.section_low hd hf h
  obtain ⟨Q⟩ := Clearing.exists_of_low ht
  have hp : 0 ≤ L := by linarith only [hl]
  have h₀ : 0 ≤ Axes.solveCost d L+2*L := by unfold Axes.solveCost; positivity
  obtain ⟨M,hM,hg⟩ := Q.frame ht hd h₀ h
  have hs := Axes.parameter A.S hd (A.target_good hp h)
  have hm : 0 ≤ (d:ℝ)*L := by positivity
  unfold cost at he
  refine ⟨⟨A,M,hg,fun i j => (hM i j).trans (exp_monotone ?_),
    ht.raise ?_,hs.raise ?_⟩⟩ <;>
    unfold Axes.solveCost <;> linarith only [he,hl,hm]

end Resolution

end DH
end FourTerm
