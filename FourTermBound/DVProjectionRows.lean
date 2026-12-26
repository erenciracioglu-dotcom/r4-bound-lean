module

public import FourTermBound.DVEliminatedBounds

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

namespace Clearing
variable (Q : Clearing T B)

lemma graph_iff {R : System d f} (v : Vec f) :
    v ∈ Signal.nullspace (R.image Q.reduce) ↔ vanishes R (T v,v) := by
  constructor
  · intro h p hp
    have he := h _ (mem_image_of_mem Q.reduce hp)
    rw [Q.projects] at he
    exact (mul_eq_zero.mp he).resolve_left (by exact_mod_cast Q.positive.ne')
  intro h p hp
  obtain ⟨p,hr,rfl⟩ := mem_image.mp hp
  rw [Q.projects]
  have ht : rowValue p.1 (T v) + rowValue p.2 v = 0 := h p hr
  rw [ht,mul_zero]

include Q in
lemma frame {R : System d f} (hT : LowMap B T) (hd : (d:ℝ) ≤ L)
    (hb : 0 ≤ B) (h : lowRows R L) :
    ∃ M : Frame f, M.good (B+(L+(L+B)+1)) ∧
      ∀ v, M.space.mem v ↔ vanishes R (T v,v) := by
  obtain ⟨M,hM⟩ := Signal.Selection.select (R.image Q.reduce)
  refine ⟨M,hM.uses.height (by have := (Nat.cast_nonneg _).trans hd; positivity) ?_,?_⟩
  · intro p hp
    obtain ⟨p,hr,rfl⟩ := mem_image.mp hp
    exact Q.height hT hd hb (h _ hr)
  intro v
  rw [← Q.graph_iff,M.mem,hM.iff]

end Clearing

end DH
end FourTerm
