module

public import FourTermBound.DVDHPrincipal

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

variable {G : Law d k} {H₀ : AddSubgroup (Vec k)} {L B : ℝ}
  {K₀ : Vec d →ₗ[ℝ] Vec d}


open Smoothing
variable {g : Orbit n d k} {e r₀ g₀ : Orbit J.n d k}
  {P : DI.Sample.Path n J.n} {θ : Pt J.n → Vec d}

namespace Top
variable (T : Top F H₀ J L g K₀ q P g₀)
  (hb : 100 ≤ b) (hf : Data F b) (hl : b ≤ L) (hB : 8*L ≤ B)
  (hk : Param K₀ L) (x : Vec d) (hx : Bounded x 1)

lemma shape : Shape (T.coords hb hf hl hB hk x hx) g P (expand k q K₀) := by
  refine ⟨⟨product F.G (still J.n (x,0)) T.e,fun _ => rfl⟩,fun _ => rfl,fun _ => rfl,
    fun y hy => T.ranges hf hl hB x hx y hy,?_,T.rat.compat⟩
  exact T.denom.trans (exp_monotone (by linarith only [hb,hl,hB]))

include T hb hf hl hB hk in
lemma realize (h₀ : g.X 0 = 0) :
    ∃ (W : Signal.Coordinates F H₀ J.sites b B (exp (-b)) (d+k))
      (u : Pt J.n → Vec (d+k)), Shape W g P (expand k q K₀) ∧ Phase.Coordinates u ∧
      ∀ y, Signal.equivalent F H₀ (pointAt g₀ y) (W.test.formula y (u y)) := by
  obtain ⟨x,u,hx,hu,he⟩ := insert_affine T.positive T.affine h₀ T.commute T.relation
  refine ⟨T.coords hb hf hl hB hk x hx,u,T.shape hb hf hl hB hk x hx,hu,fun y => ?_⟩
  have h := he y
  rw [T.rat.eval] at h
  exact h

end Top

end DH
end FourTerm
