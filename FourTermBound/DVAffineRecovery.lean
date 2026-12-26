module

public import FourTermBound.DVPrincipalPart
public import FourTermBound.DVChangeLeft
public import FourTermBound.DVRealCoefficients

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

variable {G : Law d k} {H₀ : AddSubgroup (Vec k)}
  (g h : Orbit n d k)

def bump (x : Signal.Pair d k) (z : Vec k) : Signal.Pair d k :=
  (x.1,x.2+z)

def lower (g : Orbit n d k) (x : Pt n) := g.Z x - (principal g x).2

lemma lower.affine : Phase.Coordinates (lower g) :=
  fun i => high.remainder (g.quad i)

lemma restore (h₀ : g.X 0 = h.X 0)
    (hs : ∀ y, Signal.ModCenter H₀ (principal g y) (principal h y)) :
    ∃ c : Pt n → Vec k, Phase.Coordinates c ∧
      ∀ y, Signal.ModCenter H₀ (pointAt g y) (bump (pointAt h y) (c y)) := by
  refine ⟨fun y => lower g y - lower h y,
    fun i => (lower.affine g i).sub (lower.affine h i),fun y => ⟨?_,?_⟩⟩
  · have hx : g.X y-g.X 0 = h.X y-h.X 0 := (hs y).1
    rw [h₀] at hx
    exact sub_left_inj.mp hx
  · change h.Z y+(lower g y-lower h y)-g.Z y ∈ H₀
    rw [show h.Z y+(lower g y-lower h y)-g.Z y =
      (principal h y).2-(principal g y).2 by unfold lower; abel]
    exact (hs y).2

theorem recover (F : Test d k)
    (hs : ∀ y, Signal.ModCenter H₀ (principal g y) (principal h y)) :
    ∃ (x : Vec d) (c : Pt n → Vec k), Bounded x 1 ∧ Phase.Coordinates c ∧
      ∀ y, Signal.equivalent F H₀ (pointAt g y)
        (bump (F.G.prod (x,0) (pointAt h y)) (c y)) := by
  obtain ⟨p,hp⟩ := floor_reduce (g.X 0 - h.X 0)
  let x := g.X 0 - h.X 0 + asReal p
  let u := product F.G g (still n (asReal p,asReal (0 : Pt k)))
  let v := product F.G (still n (x,0)) h
  have h₀ : u.X 0 = v.X 0 := by
    change g.X 0 + asReal p = x + h.X 0
    unfold x
    abel
  have he (y) : Signal.ModCenter H₀ (principal u y) (principal v y) := by
    simp only [u,v,principal.product,principal.still,Signal.start_zero,Law.prod_zero]
    exact hs y
  obtain ⟨c,hc,hd⟩ := restore u v h₀ he
  refine ⟨x,c,hp,hc,fun y => ?_⟩
  exact (Signal.equivalent.right_lattice F (pointAt g y) p 0).trans ((hd y).agrees F)

end DH
end FourTerm
