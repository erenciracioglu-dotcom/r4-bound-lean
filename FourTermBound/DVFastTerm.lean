module

public import FourTermBound.DVExpandedBounds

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

def horizontal (K₀ : Vec d →ₗ[ℝ] Vec d) (a : Phase.Coordinates θ) (k : ℕ) :
    Orbit m d k :=
  ⟨fun y => K₀ (θ y),0,a.through K₀,fun _ => Quadratic.const _⟩

def fast (g : Orbit n d k) (P : DI.Sample.Path n m) (K₀ : Vec d →ₗ[ℝ] Vec d)
    (θ : Pt m → Vec d) (y : Pt m) : Signal.Pair d k :=
  let p := principal g (motion P.1 y)
  (p.1 + K₀ (θ y - θ 0),p.2)

def composed (G : Law d k) (e : Orbit m d k) (g : Orbit n d k) (P : DI.Sample.Path n m)
    (K₀ : Vec d →ₗ[ℝ] Vec d) (a : Phase.Coordinates θ) (r₀ : Orbit m d k) :=
  product G e (product G (pull g P) (product G (horizontal K₀ a k) r₀))

lemma principal.horizontal (K₀ : Vec d →ₗ[ℝ] Vec d) (a : Phase.Coordinates θ) (y : Pt m) :
    principal (DH.horizontal K₀ a k) y = (K₀ (θ y-θ 0),0) := by
  rw [map_sub]
  exact Prod.ext rfl (funext fun _ => high.affine (Affine.const 0) y)

lemma principal.fast (a : Phase.Coordinates θ) (h₀ : g.X 0 = 0)
    (hc : ∀ u x, G.cross (K₀ u) (g.X x) ∈ H₀) (y : Pt m) :
    Signal.ModCenter H₀ (DH.fast g P K₀ θ y)
      (G.prod (principal (DH.pull g P) y) (principal (DH.horizontal K₀ a k) y)) := by
  rw [principal.pull,principal.horizontal]
  simp only [DH.fast,principal,Signal.ModCenter,Law.prod,add_zero,
    add_sub_cancel_left,h₀,sub_zero,true_and]
  rw [Signal.cross_reverse]
  exact H₀.neg_mem (hc _ _)

lemma principal.composed (a : Phase.Coordinates θ) (h₀ : g.X 0 = 0)
    (hc : ∀ u x, G.cross (K₀ u) (g.X x) ∈ H₀)
    (hs : ∀ y, Signal.ModCenter H₀ (principal g₀ y)
      (G.prod (principal e y) (G.prod (DH.fast g P K₀ θ y) (principal r₀ y))))
    (y : Pt m) :
    Signal.ModCenter H₀ (principal g₀ y) (principal (DH.composed G e g P K₀ a r₀) y) := by
  simp only [DH.composed,principal.product]
  rw [← Law.assoc G (principal (DH.pull g P) y)]
  exact (hs y).trans (((principal.fast a h₀ hc y).right G _).left G _)

end DH
end FourTerm
