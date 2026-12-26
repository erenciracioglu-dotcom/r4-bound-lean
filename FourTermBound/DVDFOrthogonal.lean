module

public import FourTermBound.DVDFCross

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DF.Tensor
open Function
variable {α β κ Ω : Type} [DecidableEq α] [DecidableEq β]
  {μ : β → Measure α} {ν : Measure Ω} {a : Ω → ℝ} {X : Ω → β → α}
  {s t : Finset β} {i : β} {k q : ℕ} {C L R ε : ℝ}

variable [Fintype κ] [DecidableEq κ] {H : (κ → β) → Prop}

variable [Fintype β] {S : Finset κ} {j : κ}

variable {F : (κ → β × α) → ℝ} {v u : κ → β}

def Unique (H : (κ → β) → Prop) :=
  ∀ v u, H v → H u → univ.image v = univ.image u → v = u

omit [DecidableEq α] in
lemma Centered.mapped (h : Centered μ F) (hn : Normal μ) (v : κ → β)
    (hf : ¬Injective v → ∀ u, F (join v u) = 0) (z : β → α) :
    total μ univ (fun w => (entry F v w)^2) z =
      total (μ ∘ v) univ (fun w => F (join v w)^2) (z ∘ v) := by
  by_cases he : Injective v
  · exact Tensor.mapped hn he (fun _ => mem_univ _) (fun w => F (join v w)^2) z
  simp only [h.repeated v he,hf he,zero_pow (by decide : (2:ℕ) ≠ 0),zero_total]

theorem ortho (h : ∀ i, Full (μ i)) (ν : Measure Ω) (X : Ω → β → α) (a : Ω → ℝ)
    (hH : legal s H) (hu : Unique H) (w : κ → β × α) (z : β → α) :
    total μ univ (fun t => polynomial (array μ ν X a H) t ^ 2) z =
      sectionSum μ (array μ ν X a H) univ w := by
  have hc := centered h (fun v hv => (hH v hv).1) ν X a
  have hx (v u : κ → β) (he : univ.image v = univ.image u) (hne : v ≠ u) (z : β → α) :
      entry (array μ ν X a H) v z * entry (array μ ν X a H) u z = 0 := by
    by_cases hv : H v
    · have hh : ¬H u := fun ht => hne (hu _ _ hv ht he)
      simp only [entry,array_read,ite_eq_right hh,mul_zero]
    simp only [entry,array_read,ite_eq_right hv,zero_mul]
  rw [hc.square_sum hx,sectionSum,unbundle μ _ w (fun v => z ∘ v)]
  refine sum_congr rfl fun v _ => hc.mapped (fun i => (h i).unit) v ?_ z
  intro he t
  rw [array_read,ite_eq_right (fun hv => he (hH v hv).1)]

lemma bessel_aux (ν : Measure Ω) (a g : Ω → ℝ) (C : ℝ)
    (ha : ∀ x ∈ ν.atoms, 0 ≤ a x ∧ a x ≤ C) :
    2 * mass ν (fun x => a x*g x) ≤ C * mass ν a + mass ν (fun x => g x^2) := by
  rw [← weight_move,← weight_move,mass,mass,mass,← sum_add_distrib]
  apply sum_le_sum
  intro x hx
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (ν.pos x hx)
  nlinarith only [mul_le_mul_of_nonneg_right (ha x hx).2 (ha x hx).1, sq_nonneg (a x-g x)]

theorem bessel (h : ∀ i, Full (μ i)) (hH : legal s H) (hu : Unique H)
    (hc : Close μ ν X (2*Fintype.card κ) ε) (hf : Slots (array μ ν X a H) L)
    (ha : ∀ x ∈ ν.atoms, 0 ≤ a x ∧ a x ≤ C) (w : κ → β × α) (z : β → α) :
    sectionSum μ (array μ ν X a H) univ w ≤
      C*mass ν a + ((Fintype.card β:ℝ)^(2*Fintype.card κ))*(ε*L^2) := by
  have hp := (le_abs_self _).trans (hc.power hf z)
  rw [ortho h ν X a hH hu w z] at hp
  have he := bessel_aux ν a (fun x => polynomial (array μ ν X a H) (X x)) C ha
  linarith only [he,hp,duality h ν X a H w]

end DF.Tensor
end FourTerm
