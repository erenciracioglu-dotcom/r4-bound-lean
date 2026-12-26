module

public import FourTermBound.DVFastTerm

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


variable {g : Orbit n d k} {e r₀ g₀ : Orbit m d k}
  {θ : Pt m → Vec d}

lemma bump.left (G : Law d k) (x y : Signal.Pair d k) (v : Vec k) :
    G.prod (bump x v) y = bump (G.prod x y) v := by
  refine Prod.ext rfl ?_
  simp only [Law.prod,bump]
  abel

lemma bump.right (G : Law d k) (x y : Signal.Pair d k) (v : Vec k) :
    G.prod x (bump y v) = bump (G.prod x y) v := by
  refine Prod.ext rfl ?_
  simp only [Law.prod,bump]
  abel

lemma expanded_formula (hq : 0 < q) (a : Phase.Coordinates θ)
    (x : Vec d) (z : Pt m → Vec k) (y : Pt m) :
    G.prod (G.prod (x,0) (pointAt e y))
      (G.prod (pointAt g (site P y))
        (G.prod (expand k q K₀ (combine q (θ y) (z y))) (pointAt r₀ y))) =
      bump (G.prod (x,0) (pointAt (composed G e g P K₀ a r₀) y)) (z y) := by
  rw [expand.combine hq,Law.assoc G (x,0)]
  rw [show (K₀ (θ y),z y) = bump (K₀ (θ y),0) (z y) by simp [bump]]
  rw [bump.left,bump.right,bump.right,bump.right]
  rfl

lemma insert_affine (hq : 0 < q) (a : Phase.Coordinates θ) (h₀ : g.X 0 = 0)
    (hc : ∀ u x, F.G.cross (K₀ u) (g.X x) ∈ H₀)
    (hs : ∀ y, Signal.ModCenter H₀ (principal g₀ y)
      (F.G.prod (principal e y) (F.G.prod (fast g P K₀ θ y) (principal r₀ y)))) :
    ∃ (x : Vec d) (u : Pt m → Vec (d+k)), Bounded x 1 ∧ Phase.Coordinates u ∧
      ∀ y, Signal.equivalent F H₀ (pointAt g₀ y)
        (F.G.prod (F.G.prod (x,0) (pointAt e y))
          (F.G.prod (pointAt g (site P y))
            (F.G.prod (expand k q K₀ (u y)) (pointAt r₀ y)))) := by
  obtain ⟨x,z,hx,hz,he⟩ := recover g₀ _ F (principal.composed a h₀ hc hs)
  refine ⟨x,fun y => combine q (θ y) (z y),hx,combine.affine a hz,fun y => ?_⟩
  rw [expanded_formula hq a]
  exact he y

end DH
end FourTerm
