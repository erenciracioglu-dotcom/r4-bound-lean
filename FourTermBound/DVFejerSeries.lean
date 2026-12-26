module

public import FourTermBound.DVCovariant
public import FourTermBound.DVKernel

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Fejer
open Grid Fourier Integral DJ
open scoped ComplexConjugate
variable {k d : ℕ} {F : Test d k} {b r : ℝ}

def dif (p : Pt k × Pt k) := p.1-p.2
def rows (s : Finset (Pt k)) := (s ×ˢ s).image dif
def fiber (s : Finset (Pt k)) (u : Pt k) := (s ×ˢ s).filter fun p => dif p = u
def weight (s : Finset (Pt k)) (u : Pt k) := ((fiber s u).card:ℝ) / s.card

lemma weight_le (s : Finset (Pt k)) (u : Pt k) : weight s u ≤ 1 := by
  have h : (fiber s u).card ≤ s.card := by
    apply card_le_card_of_injOn Prod.fst
    · intro p hp
      exact (mem_product.mp (mem_filter.mp hp).1).1
    · intro p hp q hq e
      refine Prod.ext e ?_
      have h₁ := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
      unfold dif at h₁
      rw [e] at h₁
      exact sub_right_injective h₁
  exact div_le_one_of_le₀ (Nat.cast_le.mpr h) (Nat.cast_nonneg _)

def series (s : Finset (Pt k)) (F : Test d k) (x : Vec d) (z : Vec k) :=
  ∑ u ∈ rows s, ((weight s u:ℂ)*coef F u x)*character u z

lemma series_eq {s : Finset (Pt k)} (hs : s.Nonempty) (F : Test d k) (x : Vec d) (z : Vec k) :
    (s.card:ℂ) * series s F x z = ∑ i ∈ s, ∑ j ∈ s, coef F (i-j) x * character (i-j) z := by
  have hn : (s.card:ℂ) ≠ 0 := by exact_mod_cast (card_pos.mpr hs).ne'
  have he := sum_fiberwise_of_maps_to' (s:=s ×ˢ s) (g:=dif)
    (fun _ h => mem_image_of_mem dif h) (fun u => coef F u x * character u z)
  rw [sum_product] at he
  unfold series rows
  rw [mul_sum]
  refine Eq.trans ?_ he
  apply sum_congr rfl
  intro u _
  rw [sum_const,nsmul_eq_mul,weight,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_natCast]
  unfold fiber
  field_simp

def smooth (s : Finset (Pt k)) (F : Test d k) (x : Vec d) (z y : Vec k) :=
  (K s y:ℂ) * F.F x (z-y)

lemma smooth_bound (s : Finset (Pt k)) (F : Test d k) (x : Vec d) (z : Vec k) :
    finite (smooth s F x z) := by
  apply (bounded _).mul
  refine ⟨1,fun y => ?_⟩
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (F.cap _ _).1]
  exact (F.cap _ _).2

theorem smooth_eq {s : Finset (Pt k)} (hs : s.Nonempty) (F : Test d k) (x : Vec d) (z : Vec k) :
    take (smooth s F x z) = (s.card:ℂ) * series s F x z := by
  have he : smooth s F x z = fun y => ∑ i ∈ s, ∑ j ∈ s, integrand F x z (i-j) y := by
    funext y
    simp only [smooth,expand,sum_mul,integrand]
  rw [series_eq hs,he,Integral.sum (fun i _ =>
    finite.sum (s:=s) (fun j _ => int_bounded F x z (i-j)))]
  apply sum_congr rfl
  intro i _
  rw [Integral.sum (fun j _ => int_bounded F x z (i-j))]
  exact sum_congr rfl fun j _ => convolution F x z (i-j)

end Fejer
end FourTerm
