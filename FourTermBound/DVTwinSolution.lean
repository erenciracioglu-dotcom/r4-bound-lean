module

public import FourTermBound.DVTwinLines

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

def Individual (J : Box) (L : ℝ) (R : System d f) (X : Line J.n d) (Y : Line J.n f) :=
  ∀ r ∈ R, ∃ (e u : Line J.n d) (E v : Line J.n f),
    Slow J L e ∧ RationalAt L u ∧ Slow J L E ∧ RationalAt L v ∧
    ∀ y, rowValue r.1 (X y-e y-u y) + rowValue r.2 (Y y-E y-v y) = 0

def Combined (J : Box) (B : ℝ) (R : System d f) (X : Line J.n d) (Y : Line J.n f) :=
  ∃ (e u : Line J.n d) (E v : Line J.n f),
    Slow J B e ∧ RationalAt B u ∧ Slow J B E ∧ RationalAt B v ∧
    ∀ y, vanishes R (X y-e y-u y,Y y-E y-v y)

lemma Individual.separate (hl : 0 ≤ L) (h : Individual J L R X Y) :
    Separate J (L+L) (R.image flatten) (stack X Y) := by
  intro p hp
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hp
  obtain ⟨e,u,E,v,he,hu,hE,hv,ha⟩ := h r hr
  refine ⟨stack e E,stack u v,(stack_slow he hE).raise (le_add_of_nonneg_right hl),
    stack_rat hu hv,fun y => ?_⟩
  rw [eval_pair]
  simp only [Pi.sub_apply,stack,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Fin.append_left,Fin.append_right]
  exact ha y

lemma split_joint (h : Joint J B (R.image flatten) (stack X Y)) :
    Combined J B R X Y := by
  obtain ⟨e,u,he,hu,ha⟩ := h
  refine ⟨takeLine (Fin.castAdd f) e,takeLine (Fin.castAdd f) u,
    takeLine (Fin.natAdd d) e,takeLine (Fin.natAdd d) u,take_slow _ he,take_rat _ hu,
    take_slow _ he,take_rat _ hu,fun y r hr => ?_⟩
  have ht := ha y (flatten r) (mem_image_of_mem _ hr)
  rw [eval_pair] at ht
  simp only [Pi.sub_apply,stack,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
    Fin.append_left,Fin.append_right] at ht
  exact ht

theorem simultaneous (hl : 0 ≤ L) (hd : ((d+f:ℕ):ℝ) ≤ L+L) (hb : lowRows R L)
    (h : Individual J L R X Y) (hc : cost (d+f) (L+L) ≤ B) : Combined J B R X Y := by
  refine split_joint (join (by positivity) hd ?_ (h.separate hl) hc)
  intro p hp
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hp
  exact fun i => (bounded hb r hr i).trans (exp_monotone (le_add_of_nonneg_right hl))

end Stacked

end DH
end FourTerm
