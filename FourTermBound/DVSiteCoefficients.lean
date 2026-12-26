module

public import FourTermBound.DVColumnEstimate
public import FourTermBound.DVSampleRanges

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


variable {Y : Line I.n f} {w : Pt I.n → ℝ}


namespace Cluster
variable {C : Cluster I.n A.d A.k f}

/-- DH (5), simultaneously for every equation of U and every site coordinate. -/
theorem site_coefficients (hr : Ranges I J N U b) (hC : C.Valid A.F.G L)
    (hL : 10 ≤ L) (hn : 20*L ≤ log N)
    (hp : exp (-L) ≤ (rule I J.n U).prob (available J b L A w C)) :
    Approximates C.M C.X U N L := by
  have hN := hr.toSides.nonzero
  have h₄ : 4 ≤ N := by
    have ht : (4:ℝ) ≤ N := by
      linarith only [hn,hL,log_le_sub_one_of_pos (by positivity : 0 < (N:ℝ))]
    exact_mod_cast ht
  have hu (i) : N ≤ U i := by
    have hl : (1:ℝ) ≤ N := by exact_mod_cast hN
    have ht : (N:ℝ) ≤ (N:ℝ)^66 := le_self_pow₀ hl (by decide)
    exact_mod_cast ht.trans (many_choices hr i)
  let j : Fin J.n := ⟨0,by rw [hr.dim]; decide⟩
  obtain ⟨p,hp',hh⟩ := common_column hC hr.toSides h₄ hL j hp
  exact coefficient_estimate hN hL hn hu hp' hh

end Cluster

end DH
end FourTerm
