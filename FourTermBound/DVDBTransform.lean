module

public import FourTermBound.DVDBBlend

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

def transform (f : G → ℝ) (χ : CharG G) : ℂ :=
  coeff f χ / (Fintype.card G:ℂ)

lemma transform_cap (hf : ∀ x, |f x| ≤ b) (χ : CharG G) :
    ‖transform f χ‖ ≤ b := by
  have hn : 0 < (Fintype.card G:ℝ) := by positivity
  rw [transform,norm_div,Complex.norm_natCast,div_le_iff₀ hn,mul_comm]
  apply (norm_sum_le _ _).trans
  rw [← card_univ,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun x _ => by simpa [char_norm,norm_mul] using hf x

lemma paired (f g : G → ℝ) :
    (∑ χ : CharG G, coeff f χ * conj (coeff g χ)) =
      (Fintype.card G:ℂ)*∑ x, ((f x*g x:ℝ):ℂ) := by
  have he (χ : CharG G) :
      coeff f χ * conj (coeff g χ) = ∑ x, ∑ y, ((f x:ℂ)*(g y:ℂ))*χ (x-y) := by
    simp only [coeff,map_sum,sum_mul,mul_sum,map_mul,Complex.conj_ofReal,char_sub]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  simp_rw [he]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  simp_rw [← mul_sum,orth_sum]
  simp only [mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true,Complex.ofReal_mul]
  ring

lemma duality (f g : G → ℝ) :
    (∑ χ : CharG G, transform f χ * conj (transform g χ)) =
      (av (fun x => f x * g x):ℂ) := by
  simp only [transform,map_div₀,map_natCast,div_mul_div_comm,← sum_div,paired,
    av,FourTerm.avg,card_univ,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_natCast]
  have hn : (Fintype.card G:ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α:=G)).ne'
  field_simp

lemma spec_sq (hz : Z.Nonempty) :
    (∑ χ : CharG G, ‖spec Z χ‖^2) ≤ size (univ : Finset G)/size Z := by
  rw [spec,parseval,ShiftRoth.size,card_univ,div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hh := sum_le_sum (s:=univ) (fun x _ =>
    mul_le_mul_of_nonneg_right (mass_le Z x) (mass_nn Z x))
  simp only [sq,← mul_sum,mass_one hz,mul_one,one_div] at hh ⊢
  exact hh

end DB
end FourTerm
