module

public import FourTermBound.DVTwinSolution
public import FourTermBound.DVSeparateProjection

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

namespace Stacked
variable {X : Line J.n d} {Y : Line J.n f}

variable {E u : Line J.n d} {F₁ v : Line J.n f}

lemma eval_stack (r : Eqn d f) (X : Line n d) (Y : Line n f) (y : Pt n) :
    rowValue (flatten r) (stack X Y y) = rowValue r.1 (X y) + rowValue r.2 (Y y) := by
  rw [eval_pair]
  simp only [stack,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Fin.append_left,Fin.append_right]

lemma separate_pair (hl : 1 ≤ B) (hd : ((d+f:ℕ):ℝ) ≤ B) (hb : lowRows R B)
    (hs : Slow J (B+1) E) (hs' : Slow J (B+1) F₁)
    (hr : RationalAt (B+B) u) (hr' : RationalAt (B+B) v)
    (he : ∀ y, vanishes R (E y+u y,F₁ y+v y))
    (hn : ∀ i, exp (8*B) < edge J i) :
    (∀ y, vanishes R (E y,F₁ y)) ∧ (∀ y, vanishes R (u y,v y)) := by
  obtain ⟨M,hM⟩ := Signal.Selection.select (R.image flatten)
  have hg : M.good B := by
    apply hM.uses.height (by linarith only [hl])
    intro p hp
    obtain ⟨r,ht,rfl⟩ := mem_image.mp hp
    exact bounded hb r ht
  have hm (y) : M.space.mem (stack E F₁ y + stack u v y) := by
    apply (M.mem _).mpr
    apply (hM.iff _).mp
    intro p hp
    obtain ⟨r,ht,rfl⟩ := mem_image.mp hp
    have h : rowValue r.1 (E y+u y) + rowValue r.2 (F₁ y+v y) = 0 := he y r ht
    rw [DJ.char_add,DJ.char_add] at h
    rw [DJ.char_add,eval_stack,eval_stack]
    linarith only [h]
  obtain ⟨ha,hc⟩ := separate_projection hg hd (stack_slow hs hs') (stack_rat hr hr') hm
    (fun i => lt_of_le_of_lt (exp_monotone (by linarith only [hl])) (hn i))
  constructor
  · intro y r ht
    have h := hM.covers _ (ha y) _ (mem_image_of_mem flatten ht)
    rw [eval_stack] at h
    exact h
  intro y r ht
  have h := hM.covers _ (hc y) _ (mem_image_of_mem flatten ht)
  rw [eval_stack] at h
  exact h

end Stacked

end DH
end FourTerm
