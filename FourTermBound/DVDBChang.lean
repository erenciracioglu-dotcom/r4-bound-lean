module

public import FourTermBound.DVDBIndependent

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DB
open CZ ShiftRoth DC Grid
open scoped ComplexConjugate
set_option exponentiation.threshold 4096
variable {G : Type} [Fintype G] [AddCommGroup G]
variable {Γ Λ : Finset (CharG G)} {a L b r u w K p v t ε : ℝ}
variable {A C U P Z : Finset G} {m n : ℕ}
variable {x y h : G}
variable {φ : Vec m → ℝ} {γ : G → Vec m} {χ : CharG G} {T f g : G → ℝ}

variable {d : G → ℝ} {Ω : Finset (CharG G)}

lemma chang (hz : Z.Nonempty)
    (hc : size (univ : Finset G) ≤ exp (100*a*p)*size Z)
    (ha : 10^6 ≤ a) (hp : 1 ≤ p)
    (ho : ∀ χ ∈ Ω, 1/2 ≤ ‖spec Z χ‖) :
    ∃ Λ ⊆ Ω, size Λ ≤ 20000*a*p ∧ Spans Λ Ω := by
  obtain ⟨Λ,hl,hd,hs⟩ := independent_selection Ω
  refine ⟨Λ,hl,?_,hs⟩
  have hr : Room Z univ univ Λ.card := fun _ _ _ _ => mem_univ _
  by_contra! hh
  apply no_more univ_nonempty univ_nonempty hz hr (fun χ h => ho χ (hl h)) hd rfl
    (c:=100*a*p) hc
  change 100*(100*a*p+3) ≤ size Λ
  linarith only [hh,mul_le_mul ha hp (by norm_num) (by linarith only [ha])]

lemma spanned (hs : Spans Λ Ω) (ho : χ ∈ Ω) (hr : 0 < r) :
    ‖spec (ball Λ r) χ-1‖ ≤ (1+size Λ)*r := by
  let V := ball Λ r
  have hz : V.Nonempty := ball_ne _ hr.le
  have hh : spec V χ-1 = ∑ x, (ShiftRoth.mass V x:ℂ)*(χ x-1) := by
    simp only [mul_sub,mul_one,sum_sub_distrib,← Complex.ofReal_sum,mass_one hz,Complex.ofReal_one]
    rfl
  have eq : (1+size Λ)*r = ∑ x, ShiftRoth.mass V x*((1+size Λ)*r) := by
    rw [← sum_mul,mass_one hz,one_mul]
  rw [hh,eq]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun x _ => ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mass_nn V x)]
  by_cases hx : x ∈ V
  · exact mul_le_mul_of_nonneg_left (hs r hr.le x hx χ ho) (mass_nn _ _)
  simp only [ShiftRoth.mass,flag_zero hx,zero_div,zero_mul,le_refl]

end DB
end FourTerm
