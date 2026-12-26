module

public import FourTermBound.DVXReduce

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open scoped ComplexConjugate
namespace DX
open DG DG.Pairing
variable {G : Type} [AddCommGroup G] [Fintype G]

lemma cs_sum {ι : Type} (s : Finset ι) (f g : ι → ℝ) :
    ∑ i ∈ s, f i * g i ≤ sqrt (∑ i ∈ s, f i^2) * sqrt (∑ i ∈ s, g i^2) := by
  rw [← Real.sqrt_mul (sum_nonneg fun i _ => sq_nonneg (f i))]
  exact (le_abs_self _).trans (Real.abs_le_sqrt (sum_mul_sq_le_sq_mul_sq s f g))

lemma cs_avg {ι : Type} (s : Finset ι) (f g : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i)
    (hg : ∀ i ∈ s, 0 ≤ g i) :
    avg s (fun i => sqrt (f i) * sqrt (g i)) ≤ sqrt (avg s f) * sqrt (avg s g) := by
  have h := cs_sum s (fun i => sqrt (f i)) (fun i => sqrt (g i))
  have ef : (∑ i ∈ s, sqrt (f i)^2) = ∑ i ∈ s, f i :=
    sum_congr rfl fun i hi => Real.sq_sqrt (hf i hi)
  have eg : (∑ i ∈ s, sqrt (g i)^2) = ∑ i ∈ s, g i :=
    sum_congr rfl fun i hi => Real.sq_sqrt (hg i hi)
  rw [ef,eg] at h
  have hn : (0:ℝ) ≤ s.card := Nat.cast_nonneg _
  rw [avg,avg,avg,Real.sqrt_div (sum_nonneg hf),Real.sqrt_div (sum_nonneg hg),
    div_mul_div_comm,Real.mul_self_sqrt hn]
  exact div_le_div_of_nonneg_right h hn

lemma corr_conj (g : G → ℂ) (h : G) :
    corr (fun x => conj (g x)) (fun x => conj (g x)) h = conj (corr g g h) := by
  unfold corr
  rw [← cavg.star]
  apply cavg.congr
  intro x _
  rw [map_mul]

lemma fourth_conj (C₀ : Pairing G) (g : G → ℂ) :
    (∑ ξ, ‖C₀.coeff (fun x => conj (g x)) ξ‖^4) = ∑ ξ, ‖C₀.coeff g ξ‖^4 := by
  rw [fourth,fourth]
  unfold power
  apply avg.congr
  intro h _
  rw [corr_conj,RCLike.norm_conj]

/-- A function times a translate of another one: the mean over the
translations of the Fourier fourth moment of the product is at most the
geometric mean of the two cubes. -/
theorem shift_bound (C₀ : Pairing G) (B C : G → ℂ) :
    avg univ (fun h => ∑ ξ, ‖C₀.coeff (fun x => B x * C (x+h)) ξ‖^4) ≤
      sqrt (C₀.cube B) * sqrt (C₀.cube C) := by
  have h1 (h a : G) : corr (fun x => B x * C (x+h)) (fun x => B x * C (x+h)) a =
      corr (diff C a) (fun x => conj (diff B a x)) h := by
    unfold corr
    apply cavg.congr
    intro x _
    simp only [diff,map_mul,starRingEnd_self_apply]
    rw [add_right_comm x a h]
    ring
  have e4 (t : ℝ) : (t^2)^2 = t^4 := by ring
  have h2 (a : G) : avg univ (fun h =>
      ‖corr (fun x => B x * C (x+h)) (fun x => B x * C (x+h)) a‖^2) ≤
      sqrt (∑ ξ, ‖C₀.coeff (diff C a) ξ‖^4) * sqrt (∑ ξ, ‖C₀.coeff (diff B a) ξ‖^4) := by
    simp only [h1]
    have hp := C₀.parseval (corr (diff C a) (fun x => conj (diff B a x)))
    unfold power at hp
    rw [hp]
    have hcs := cs_sum univ (fun ξ => ‖C₀.coeff (diff C a) ξ‖^2)
      (fun ξ => ‖C₀.coeff (fun x => conj (diff B a x)) ξ‖^2)
    simp only [e4] at hcs
    rw [fourth_conj] at hcs
    refine le_trans (le_of_eq ?_) hcs
    apply sum_congr rfl
    intro ξ _
    rw [C₀.transform_corr,norm_mul,RCLike.norm_conj,mul_pow]
  calc avg univ (fun h => ∑ ξ, ‖C₀.coeff (fun x => B x * C (x+h)) ξ‖^4)
      = avg univ (fun h => avg univ (fun a =>
          ‖corr (fun x => B x * C (x+h)) (fun x => B x * C (x+h)) a‖^2)) :=
        avg.congr fun h _ => fourth C₀ _
    _ = avg univ (fun a => avg univ (fun h =>
          ‖corr (fun x => B x * C (x+h)) (fun x => B x * C (x+h)) a‖^2)) :=
        avg.commute _ _ _
    _ ≤ avg univ (fun a => sqrt (∑ ξ, ‖C₀.coeff (diff C a) ξ‖^4) *
          sqrt (∑ ξ, ‖C₀.coeff (diff B a) ξ‖^4)) := avg.mono fun a _ => h2 a
    _ ≤ sqrt (C₀.cube C) * sqrt (C₀.cube B) :=
        cs_avg univ _ _ (fun a _ => sum_nonneg fun ξ _ => by positivity)
          (fun a _ => sum_nonneg fun ξ _ => by positivity)
    _ = sqrt (C₀.cube B) * sqrt (C₀.cube C) := mul_comm _ _

end DX
end FourTerm
