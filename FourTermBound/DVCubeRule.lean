module

public import FourTermBound.DVDNCoeffShift
public import FourTermBound.DVCubeTranslate

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Rule
variable {α β : Type} (Q : Rule α) {f g : α → ℂ} {x : ℝ}

def capply (f : α → ℂ) := ∑ i ∈ Q.nodes, (Q.weight i:ℂ) * f i

lemma re (f : α → ℂ) :
    (Q.capply f).re = Q.apply (fun i => (f i).re) := by
  simp [capply,apply,Complex.re_sum]

lemma im (f : α → ℂ) :
    (Q.capply f).im = Q.apply (fun i => (f i).im) := by
  simp [capply,apply,Complex.im_sum]

lemma csub (f g : α → ℂ) :
    Q.capply (fun i => f i - g i) = Q.capply f - Q.capply g := by
  simp only [capply,mul_sub,sum_sub_distrib]

lemma cmul (f : α → ℂ) (z : ℂ) :
    Q.capply (fun i => z*f i) = z*Q.capply f := by
  simp only [capply,mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

lemma ccongr (h : ∀ i ∈ Q.nodes, f i = g i) : Q.capply f = Q.capply g :=
  sum_congr rfl fun i hi => congrArg _ (h i hi)

lemma norm_le (f : α → ℂ) : ‖Q.capply f‖ ≤ Q.apply (fun i => ‖f i‖) := by
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i hi
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Q.pos i hi)]

lemma ccap (hx : 0 ≤ x) (h : ∀ i ∈ Q.nodes, ‖f i‖ ≤ x) : ‖Q.capply f‖ ≤ x :=
  (Q.norm_le f).trans (Q.cap hx h)

lemma cclose (hx : 0 ≤ x) (h : ∀ i ∈ Q.nodes, ‖f i - g i‖ ≤ x) :
    ‖Q.capply f - Q.capply g‖ ≤ x := by
  rw [← csub]
  exact Q.ccap hx h

lemma cavg_comm (s : Finset β) (f : β → α → ℂ) :
    Q.capply (fun i => cavg s (fun j => f j i)) = cavg s (fun j => Q.capply (f j)) := by
  simp only [capply,cavg,div_eq_mul_inv,← mul_assoc,mul_sum,← sum_mul]
  rw [sum_comm]

end Rule

lemma cavg.im {α : Type} (s : Finset α) (f : α → ℂ) :
    (cavg s f).im = avg s (fun x => (f x).im) := by
  rw [cavg,avg,Complex.div_ofReal_im,Complex.im_sum]

end FourTerm
