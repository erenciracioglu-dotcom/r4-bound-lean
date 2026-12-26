module

public import FourTermBound.DVPartnerEmbedding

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

namespace Block
variable (e : Fin f ↪ Fin l)

def extendLine (X : Line n f) : Line n l where
  toFun y := pad e (X y)
  map_zero' := by
    ext i
    by_cases h : ∃ j, e j = i
    · obtain ⟨j,rfl⟩ := h
      rw [pad_at,map_zero]
      rfl
    exact pad_off e _ i h
  map_add' x y := by
    ext i
    by_cases h : ∃ j, e j = i
    · obtain ⟨j,rfl⟩ := h
      rw [Pi.add_apply,pad_at,pad_at,pad_at,map_add]
      rfl
    rw [Pi.add_apply,pad_off _ _ _ h,pad_off _ _ _ h,pad_off _ _ _ h,zero_add]

lemma extend_read (X : Line n f) (y : Pt n) : read e (extendLine e X y) = X y :=
  funext (pad_at e (X y))

lemma extend_slow {X : Line J.n f} (h : Slow J L X) : Slow J L (extendLine e X) := by
  intro y hy i
  change |pad e (X y) i| ≤ _
  by_cases hi : ∃ j, e j = i
  · obtain ⟨j,rfl⟩ := hi
    rw [pad_at]
    exact h y hy j
  rw [pad_off _ _ _ hi,abs_zero]
  exact (exp_pos _).le

lemma extend_rat {X : Line n f} (h : RationalAt L X) :
    RationalAt L (extendLine e X) := by
  obtain ⟨q,hq,he,U,hu,hv⟩ := h
  refine ⟨q,hq,he,fun x => pad e (U x),fun y => funext fun i => ?_,fun p x y h i => ?_⟩
  · change pad e (X y) i = frac q (pad e (U y)) i
    rw [hu,frac]
    by_cases hi : ∃ j, e j = i
    · obtain ⟨j,rfl⟩ := hi
      rw [pad_at,pad_at]
      rfl
    rw [pad_off _ _ _ hi,pad_off _ _ _ hi,Int.cast_zero,zero_div]
  change (p:ℤ) ∣ pad e (U x) i - pad e (U y) i
  by_cases hi : ∃ j, e j = i
  · obtain ⟨j,rfl⟩ := hi
    rw [pad_at,pad_at]
    exact hv p x y h j
  rw [pad_off _ _ _ hi,pad_off _ _ _ hi,sub_self]
  exact dvd_zero _

end Block

end DH
end FourTerm
