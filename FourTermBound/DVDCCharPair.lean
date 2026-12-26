module

public import FourTermBound.DVDCMasks

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DC
variable {G : Type} [AddCommGroup G] [Fintype G] {q : ℕ} {c ε : ℝ}
  {a b f g : G → ℝ} {d : Bool} {T : G × G ≃+ G × G}

variable {A B C D : Form G}

open scoped ComplexConjugate
variable {μ : G → ℝ} {χ ψ : G → ℂ}


variable {α : Type} [Fintype α] {u : ℂ} {W : α → ℂ} {X : α → G}
  {H : G × G → ℂ}

lemma Free.split (h : Free A B) (hH : Char H) :
    ∃ χ ψ : G → ℂ, Char χ ∧ Char ψ ∧ ∀ x, H x = χ (A x) * ψ (B x) := by
  let T := h.axes.symm
  refine ⟨fun a => H (T (a,0)),fun b => H (T (0,b)),⟨fun _ => hH.unit _,?_⟩,
    ⟨fun _ => hH.unit _,?_⟩,?_⟩
  · intro x y
    rw [← hH.add,← map_add,Prod.mk_add_mk,add_zero]
  · intro x y
    rw [← hH.add,← map_add,Prod.mk_add_mk,add_zero]
  intro x
  rw [← hH.add,← map_add,Prod.mk_add_mk,zero_add,add_zero]
  exact congrArg H (h.axes.symm_apply_apply x).symm

lemma Free.factor (h : Free A B) (f g : G → ℂ) :
    cavg univ (fun x => f (A x)*g (B x)) = cavg univ f * cavg univ g := by
  have hh : ∑ x, f (A x)*g (B x) = ∑ z : G × G, f z.1 * g z.2 :=
    Fintype.sum_bijective h.axes h.axes.bijective _ _ fun _ => rfl
  rw [cavg,cavg,cavg,hh,Fintype.sum_prod_type]
  simp only [card_univ,Fintype.card_prod,Nat.cast_mul,Complex.ofReal_mul,← mul_sum,
    ← sum_mul,div_eq_mul_inv,mul_inv]
  ring

end DC
end FourTerm
