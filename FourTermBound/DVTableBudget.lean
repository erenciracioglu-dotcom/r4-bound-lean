module

public import FourTermBound.DVTableSmooth
public import FourTermBound.DVTableDivision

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


variable {j : Fin J.n} {X : Line n f}


open Signal.Selection Smoothing
variable {V : Fin n → ℕ} {M : DK.Frame f}


namespace Table
variable (A : Table M X V N L)


lemma cheap {P : DI.Sample.Path n J.n} (hs : Sides J N)
    (hp : P.1 ∈ DI.Sample.choices J.n V) (hL : 100 ≤ L) (hn : (n:ℝ) ≤ L)
    (hf : (f:ℝ) ≤ L) (hg : M.good L)
    (he : L+(2*f*L+22*L) ≤ B) (hr : 4*f*L+f*(n*(7*L)) ≤ B) :
    Cluster.Cheap A.division J B P := by
  refine ⟨?_,(A.discrete_cost P hf hg).raise hr⟩
  intro y hy i
  exact (inv_bound hf hg (A.smooth_at hs hp hL hn y hy) i).trans (exp_monotone he)

end Table

open Cluster
lemma site_room (hb : 100 ≤ b) (hn : (n:ℝ) ≤ b) (hf : (f:ℝ) ≤ b^400) :
    let L := commonCost b
    let B := divisionCost b
    100 ≤ L ∧ (n:ℝ) ≤ L ∧ (f:ℝ) ≤ L ∧
    L+(2*f*L+22*L) ≤ B ∧ 4*f*L+f*(n*(7*L)) ≤ B := by
  have h₀ : 1 ≤ b := by linarith only [hb]
  have h₁ : b ≤ commonCost b := le_self_pow₀ h₀ (by decide)
  have h₂ : b^400 ≤ commonCost b := pow_le_pow_right₀ h₀ (by decide)
  have h₃ : 0 ≤ commonCost b := by linarith only [h₁,hb]
  have hh : 100*(b^400*(b*commonCost b)) ≤ divisionCost b := by
    rw [commonCost,← pow_succ',← pow_add]
    exact (mul_le_mul_of_nonneg_right hb (by positivity)).trans
      (by rw [← pow_succ']; exact pow_le_pow_right₀ h₀ (by decide))
  have hl : commonCost b ≤ b^400*(b*commonCost b) :=
    (le_mul_of_one_le_left h₃ h₀).trans (le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ h₀))
  have hx : (f:ℝ)*commonCost b ≤ b^400*(b*commonCost b) :=
    mul_le_mul hf (le_mul_of_one_le_left h₃ h₀) h₃ (by positivity)
  have hz : (f:ℝ)*(n*commonCost b) ≤ b^400*(b*commonCost b) :=
    mul_le_mul hf (mul_le_mul_of_nonneg_right hn h₃) (by positivity) (by positivity)
  refine ⟨hb.trans h₁,hn.trans h₁,hf.trans h₂,?_,?_⟩
  · linarith only [hh,hl,hx,h₃]
  linarith only [hh,hx,hz,hl,h₃]

end DH
end FourTerm
