module

public import FourTermBound.DVDBTorus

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

def blend (Z : Finset G) (f : G → ℝ) (x : G) :=
  ShiftRoth.avg Z (fun y => f (x-y))

def repeatAvg (Z : Finset G) (f : G → ℝ) : ℕ → G → ℝ
  | 0 => f
  | n+1 => blend Z (repeatAvg Z f n)

omit [Fintype G] in
lemma repeat_cap (hz : Z.Nonempty) (hf : Capped f 1) (n : ℕ) :
    Capped (repeatAvg Z f n) 1 := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    exact ⟨fun x => avg_nonneg fun y _ => ih.1 (x-y),fun x => avg_upper hz fun y _ => ih.2 (x-y)⟩

lemma coeff_blend (Z : Finset G) (f : G → ℝ) (χ : CharG G) :
    coeff (blend Z f) χ = coeff f χ * spec Z χ := by
  simp only [coeff,blend,← mass_avg,Complex.ofReal_sum,Complex.ofReal_mul,sum_mul]
  rw [sum_comm,← sum_mul,spec,coeff,mul_sum]
  apply sum_congr rfl
  intro y _
  have he := coeff_shift f χ (-y)
  rw [char_neg,starRingEnd_apply,starRingEnd_apply,star_star] at he
  simp only [← sub_eq_add_neg] at he
  unfold coeff at he
  rw [mul_left_comm,← he,mul_sum]
  exact sum_congr rfl (fun _ _ => by ring)

lemma coeff_repeat (Z : Finset G) (f : G → ℝ) (χ : CharG G) (n : ℕ) :
    coeff (repeatAvg Z f n) χ = coeff f χ * (spec Z χ)^n := by
  induction n with
  | zero => simp [repeatAvg]
  | succ n ih => rw [repeatAvg,coeff_blend,ih,pow_succ,mul_assoc]

omit [Fintype G] in
lemma repeat_loss (hz : Z.Nonempty) (hf : ∀ x, 0 < f x)
    (h : ∀ x, ∀ y ∈ Z, |log (f (x-y)) - log (f x)| ≤ b)
    (n : ℕ) (x : G) :
    exp (-((n:ℝ)*b))*f x ≤ repeatAvg Z f n x ∧
    repeatAvg Z f n x ≤ exp ((n:ℝ)*b)*f x := by
  induction n generalizing x with
  | zero => simp [repeatAvg]
  | succ n ih =>
    constructor
    · apply avg_lower hz
      intro y hy
      apply le_trans _ (ih (x-y)).1
      rw [← log_le_log_iff (mul_pos (exp_pos _) (hf _)) (mul_pos (exp_pos _) (hf _)),
        log_mul (exp_pos _).ne' (hf _).ne',log_mul (exp_pos _).ne' (hf _).ne',log_exp,log_exp]
      push_cast
      linarith only [(abs_le.mp (h x y hy)).1]
    apply avg_upper hz
    intro y hy
    apply le_trans (ih (x-y)).2
    rw [← log_le_log_iff (mul_pos (exp_pos _) (hf _)) (mul_pos (exp_pos _) (hf _)),
      log_mul (exp_pos _).ne' (hf _).ne',log_mul (exp_pos _).ne' (hf _).ne',log_exp,log_exp]
    push_cast
    linarith only [(abs_le.mp (h x y hy)).2]
end DB
end FourTerm
