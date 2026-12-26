module

public import FourTermBound.DVRowSection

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

namespace Base
variable (A₀ : Base R)

lemma difference_read (p : Pt d) (x y : Vec d) :
    rowValue p (x-y) = rowValue p x - rowValue p y := by
  simp only [rowValue,Pi.sub_apply,mul_sub,sum_sub_distrib]

lemma target {x : Twin d f} (h : vanishes R x) :
    A₀.S.space.mem (x.1 - A₀.sectionMap x.2) := by
  apply (A₀.S.mem _).mpr
  intro i hi
  rw [difference_read,A₀.read,sub_neg_eq_add]
  exact h _ (A₀.equation i hi)

lemma read_all {x : Twin d f} (h : A₀.S.space.mem (x.1 - A₀.sectionMap x.2))
    {p : Eqn d f} (hp : p ∈ R) :
    rowValue p.1 x.1 = rowValue p.1 (A₀.sectionMap x.2) := by
  have he := A₀.basis.covers _ h _ (mem_image_of_mem Prod.fst hp)
  rw [difference_read] at he
  exact sub_eq_zero.mp he

lemma characterize (x : Twin d f) :
    vanishes R x ↔ A₀.S.space.mem (x.1 - A₀.sectionMap x.2) ∧
      vanishes R (A₀.sectionMap x.2,x.2) := by
  constructor
  · intro h
    refine ⟨A₀.target h,fun p hp => ?_⟩
    change rowValue p.1 (A₀.sectionMap x.2) + rowValue p.2 x.2 = 0
    rw [← A₀.read_all (x:=x) (A₀.target h) hp]
    exact h p hp
  rintro ⟨ht,hv⟩ p hp
  rw [A₀.read_all (x:=x) ht hp]
  exact hv p hp

end Base

end DH
end FourTerm
