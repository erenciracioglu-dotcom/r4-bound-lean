module

public import FourTermBound.DVCorrelationTransform

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DC
open DG DG.Pairing
open scoped ComplexConjugate
variable {G : Type} [AddCommGroup G] [Fintype G] {K : Pairing G}
  {S : Finset G} {F : G → ℂ} {ε : ℝ} {z : G}

lemma flat_pair (h : K.Flat F ε) (f : G → ℂ) (z : G) :
    ‖cavg univ (fun x => corr f f x * conj (F (x+z)))‖ ≤ power f * ε := by
  have he := K.pairing (K.coeff (corr f f)) (fun x => F (x+z))
  simp only [K.invert,K.transform_corr,K.translate] at he
  rw [he,K.parseval,sum_mul]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro ξ _
  simp only [norm_mul,RCLike.norm_conj,K.norm,mul_one,← sq]
  exact mul_le_mul_of_nonneg_left (h ξ) (sq_nonneg _)

variable [DecidableEq G]

def lamp (S : Finset G) (x : G) : ℂ := if x ∈ S then 1 else 0
def ratio (S : Finset G) := (S.card:ℝ)/Fintype.card G

omit [AddCommGroup G] [DecidableEq G] in
lemma ratio_nn (S : Finset G) : 0 ≤ ratio S := by unfold ratio; positivity

omit [AddCommGroup G] in
lemma lamp_mean (S : Finset G) : cavg univ (lamp S) = (ratio S:ℂ) := by
  simp [cavg,lamp,ratio]

omit [AddCommGroup G] in
lemma lamp_power (S : Finset G) : power (lamp S) = ratio S := by
  have hh (x : G) : ‖lamp S x‖^2 = if x ∈ S then (1:ℝ) else 0 := by
    by_cases hx : x ∈ S <;> simp [lamp,hx]
  simp [power,hh,avg,ratio]

lemma lamp_corr (K : Pairing G) (S : Finset G) :
    cavg univ (corr (lamp S) (lamp S)) = (ratio S:ℂ) * ratio S := by
  have hp := K.transform_corr (lamp S) (lamp S) 0
  have hz (x : G) : K.χ 0 x = 1 := (K.symm 0 x).trans (K.zero x)
  simpa only [Pairing.coeff,hz,map_one,mul_one,lamp_mean,Complex.conj_ofReal] using hp

theorem localize (h : K.Flat F ε) (hp : S.Nonempty)
    (hf : ∀ x ∈ S, ∀ y ∈ S, F (x-y+z) = -1) : ratio S ≤ ε := by
  let f := lamp S
  have hh (x : G) : corr f f x * conj (F (x+z)) = corr f f x * (-1) := by
    simp only [corr,← cavg.mul_right]
    apply cavg.congr
    intro y _
    by_cases hy : y ∈ S
    · by_cases hx : y+x ∈ S
      · have he := hf (y+x) hx y hy
        rw [add_sub_cancel_left] at he
        rw [he,map_neg,map_one]
      simp [f,lamp,hx]
    simp [f,lamp,hy]
  have ht := flat_pair h f z
  simp only [hh,cavg.mul_right,f,lamp_corr K,lamp_power,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (ratio_nn S),norm_neg,norm_one,mul_one] at ht
  exact le_of_mul_le_mul_left ht (by unfold ratio; have := card_pos.mpr hp; positivity)

end DC
end FourTerm
