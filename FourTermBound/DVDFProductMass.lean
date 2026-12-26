module

public import FourTermBound.DVDFAtom

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DF.Tensor
variable {α β γ Ω : Type}

lemma weight_move (ν : Measure Ω) (a : Ω → ℝ) (L : ℝ) :
    mass ν (fun x => L*a x) = L*mass ν a := by
  simp only [mass,mul_sum,mul_left_comm L]

lemma mass_sum (ν : Measure Ω) (s : Finset γ) (f : γ → Ω → ℝ) :
    mass ν (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, mass ν (f i) := by
  simp only [mass,mul_sum]
  rw [sum_comm]

lemma abs_mass (ν : Measure Ω) (f : Ω → ℝ) :
    |mass ν f| ≤ mass ν (fun x => |f x|) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro x hx
  rw [abs_mul,abs_of_nonneg (ν.pos x hx)]

lemma mass_le (ν : Measure Ω) {f g : Ω → ℝ} (h : ∀ x ∈ ν.atoms, f x ≤ g x) :
    mass ν f ≤ mass ν g :=
  sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (h _ hx) (ν.pos x hx)

variable [DecidableEq β]

lemma total_mass (μ : β → Measure α) (s : Finset β) (ν : Measure Ω)
    (f : Ω → (β → α) → ℝ) (w : β → α) :
    total μ s (fun z => mass ν (fun x => f x z)) w =
      mass ν (fun x => total μ s (f x) w) := by
  simp only [mass,linear,scale]

lemma factor_sum (μ : β → Measure α) (s : Finset β) (f : β → α → ℝ) (z : β → α) :
    total μ s (fun w => ∏ i ∈ s, f i (w i)) z = ∏ i ∈ s, mass (μ i) (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [empty]
  | @insert x s hx ih =>
    rw [inner μ hx,prod_insert hx]
    have he : one μ x (fun w => ∏ i ∈ insert x s, f i (w i)) =
        fun w => mass (μ x) (f x) * ∏ i ∈ s, f i (w i) := by
      ext w
      have ht (a : α) : ∏ i ∈ s, f i (Function.update w x a i) = ∏ i ∈ s, f i (w i) :=
        prod_congr rfl fun i hi => by
          rw [Function.update_of_ne (show i ≠ x from fun h => hx (h ▸ hi))]
      simp only [one,prod_insert hx,Function.update_self,ht,mass,sum_mul,mul_assoc]
    rw [he,scale,ih]

end DF.Tensor
end FourTerm
