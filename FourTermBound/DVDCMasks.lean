module

public import FourTermBound.DVDCCount
public import FourTermBound.DVCMean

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


structure Char (χ : G → ℂ) : Prop where
  unit : ∀ x, ‖χ x‖ = 1
  add : ∀ x y, χ (x+y) = χ x * χ y

def mask (χ : G → ℂ) (i s : Bool) (x : G) :=
  let r := if i then (χ x).im else (χ x).re
  1/2 + (if s then r else -r)/4

def masked (μ φ : G → ℝ) (x : G) := 1 + φ x * (μ x-1)

structure Tests (q : ℕ) (c : ℝ) (μ : G → ℝ) : Prop where
  full : Control q c μ
  part : ∀ χ, Char χ → ∀ i s, Control q c (masked μ (mask χ i s))

def excess (c : ℝ) := 152*(c^6 - 1)

lemma excess_nn (hc : 1 ≤ c) : 0 ≤ excess c := by
  unfold excess
  exact mul_nonneg (by norm_num) (sub_nonneg.mpr (one_le_pow₀ hc))

omit [Fintype G] in
lemma Char.mask_bound (hχ : Char χ) (i s : Bool) (x : G) :
    1/4 ≤ mask χ i s x ∧ mask χ i s x ≤ 3/4 := by
  have hr := abs_le.mp ((Complex.abs_re_le_norm (χ x)).trans_eq (hχ.unit x))
  have hi := abs_le.mp ((Complex.abs_im_le_norm (χ x)).trans_eq (hχ.unit x))
  cases i <;> cases s <;> norm_num [mask] <;> constructor <;> linarith only [hr.1,hr.2,hi.1,hi.2]

omit [Fintype G] [AddCommGroup G] in
lemma mask_flip (χ : G → ℂ) (i s : Bool) (x : G) :
    mask χ i (!s) x = 1 - mask χ i s x := by
  cases s <;> simp [mask] <;> ring

omit [Fintype G] [AddCommGroup G] in
lemma extract (μ : G → ℝ) (χ : G → ℂ) (x : G) :
    χ x * ((μ x:ℂ) - 1) =
      2 * (((masked μ (mask χ false true) x:ℂ) - masked μ (mask χ false false) x)
        + Complex.I * ((masked μ (mask χ true true) x:ℂ) - masked μ (mask χ true false) x)) := by
  have he : ((χ x).re:ℂ) + Complex.I * ((χ x).im:ℂ) = χ x := by
    rw [mul_comm,Complex.re_add_im]
  simp only [masked,mask,Bool.false_eq_true,ite_true,ite_false,Complex.ofReal_add,
    Complex.ofReal_one,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_sub,
    Complex.ofReal_neg,Complex.ofReal_ofNat]
  linear_combination -((μ x:ℂ)-1)*he

end DC
end FourTerm
