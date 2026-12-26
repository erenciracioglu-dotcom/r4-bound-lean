module

public import FourTermBound.DVWave
public import FourTermBound.DVFinite

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open scoped ComplexConjugate

def cavg {α : Type} (s : Finset α) (f : α → ℂ) := (∑ i ∈ s, f i)/((s.card:ℝ):ℂ)

namespace cavg
variable {α β : Type} {s : Finset α} {f g : α → ℂ} {r : ℝ}

lemma congr (h : ∀ x ∈ s, f x = g x) : cavg s f = cavg s g := by
  unfold cavg
  rw [sum_congr rfl h]

lemma re (s : Finset α) (f : α → ℂ) :
    (cavg s f).re = avg s (fun x => (f x).re) := by rw [cavg,avg,Complex.div_ofReal_re,Complex.re_sum]

lemma cast (s : Finset α) (g : α → ℝ) :
    cavg s (fun i => (g i:ℂ)) = (avg s g:ℂ) := by
  rw [cavg,avg,Complex.ofReal_div,Complex.ofReal_sum]

lemma const (hs : s.Nonempty) (z : ℂ) : cavg s (fun _ => z) = z := by
  have hp : (s.card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hs).ne'
  rw [cavg,sum_const,nsmul_eq_mul,Complex.ofReal_natCast,mul_comm,mul_div_cancel_right₀]
  exact_mod_cast hp

lemma add (s : Finset α) (f g : α → ℂ) :
    cavg s (fun i => f i + g i) = cavg s f + cavg s g := by
  rw [cavg,cavg,cavg,sum_add_distrib,add_div]

lemma sub (s : Finset α) (f g : α → ℂ) :
    cavg s (fun i => f i - g i) = cavg s f - cavg s g := by
  rw [cavg,cavg,cavg,sum_sub_distrib,sub_div]

lemma mul (s : Finset α) (f : α → ℂ) (z : ℂ) :
    cavg s (fun i => z * f i) = z * cavg s f := by
  rw [cavg,cavg,← mul_sum,mul_div_assoc]

lemma mul_right (s : Finset α) (f : α → ℂ) (z : ℂ) :
    cavg s (fun i => f i * z) = cavg s f * z := by
  rw [cavg,cavg,← sum_mul,div_mul_eq_mul_div]

lemma comm (s : Finset α) (t : Finset β) (f : α → β → ℂ) :
    cavg s (fun i => cavg t (f i)) = cavg t (fun j => cavg s (fun i => f i j)) := by
  simp only [cavg,div_eq_mul_inv,← sum_mul]
  rw [sum_comm,mul_right_comm]

lemma norm_le_avg (s : Finset α) (f : α → ℂ) :
    ‖cavg s f‖ ≤ avg s (fun i => ‖f i‖) := by
  rw [cavg,avg,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (Nat.cast_nonneg _)

lemma norm_le (hs : s.Nonempty) (h : ∀ i ∈ s, ‖f i‖ ≤ r) :
    ‖cavg s f‖ ≤ r := (norm_le_avg _ _).trans (avg.bound hs h)

lemma dist (hs : s.Nonempty) (h : ∀ i ∈ s, ‖f i-g i‖ ≤ r) :
    ‖cavg s f-cavg s g‖ ≤ r := by
  rw [← sub]
  exact norm_le hs h

lemma star (s : Finset α) (f : α → ℂ) :
    cavg s (fun i => conj (f i)) = conj (cavg s f) := by
  rw [cavg,cavg,map_div₀,map_sum,Complex.conj_ofReal]

lemma square (s : Finset α) (f : α → ℂ) :
    ‖cavg s f‖ ^ 2 =
      avg s (fun i => avg s (fun j => (f i * conj (f j)).re)) := by
  simp only [← re,mul,star,mul_right,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

end cavg
end FourTerm
