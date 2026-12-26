module

public import FourTermBound.DVDFHarmonic

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open scoped ComplexConjugate
namespace DF.Fourier
variable {α β : Type} {s : Finset α} {Γ : Finset (α → ℂ)} {F G χ ψ : α → ℂ}
  {a b δ r L : ℝ}

open Grid Smoothing DQ
variable {I : Box} {m n q d : ℕ} {V : Progressions n}
  {x y v w : Pt n} {Z X Y : Pt n → ℂ}


lemma congr_zero (x y : Pt n) : Matches q (x-y) 0 ↔ Matches q x y := by
  simp only [Matches,Pi.sub_apply,Pi.zero_apply,sub_zero]

lemma orthogonal (hq : 0 < q) (x y : Pt n) :
    ∑ v ∈ cube n q, tone q v x * conj (tone q v y) =
      if rems q y = rems q x then ((q^n:ℕ):ℂ) else 0 := by
  simp_rw [← tone_sub,tone]
  rw [CY.phase_sum hq,congr_zero,matches_iff,eq_comm (a:=rems q x)]
  by_cases h : rems q y = rems q x <;> simp [h]

lemma nontrivial (hq : 0 < q) (hv : v ∈ cube n q) (hne : v ≠ 0) :
    tone q v ≠ (fun _ => 1) := by
  intro bad
  have hn : ¬ Matches q v 0 := fun h => hne
    (cube_unique hv (cube_mem.mpr fun _ => by simp [hq]) h)
  have hs := CY.phase_sum hq v
  rw [ite_eq_right hn] at hs
  have ht : ∑ i ∈ cube n q, CY.phase q (CY.pairing v i) = ∑ _ ∈ cube n q, (1:ℂ) :=
    sum_congr rfl fun i _ => by rw [CY.pairing_comm]; exact congrFun bad i
  rw [ht,sum_const,nsmul_eq_mul,mul_one,cube_card] at hs
  exact (Nat.cast_ne_zero.mpr (pow_ne_zero n hq.ne')) hs

lemma tone_zero (q : ℕ) : tone (n:=n) q 0 = (fun _ => 1) := by
  funext x
  simp [tone,CY.phase,CY.pairing]

def selected (s : Finset (Pt n)) (q : ℕ) (x : Pt n) :=
  s.filter (fun y => rems q y = rems q x)

variable {B : Finset (Pt n)}

lemma mask_identity (hq : 0 < q) (B : Finset (Pt n)) (Z : Pt n → ℂ) (x : Pt n) :
    ∑ v ∈ cube n q, tone q v x * coeff B Z (tone q v) =
      ((q^n:ℕ):ℂ) * ((∑ y ∈ selected B q x, Z y)/((B.card:ℝ):ℂ)) := by
  simp only [coeff,← cavg.mul,← sum_mean]
  have he (y : Pt n) : ∑ v ∈ cube n q, tone q v x * (Z y * conj (tone q v y)) =
      if rems q y = rems q x then ((q^n:ℕ):ℂ)*Z y else 0 := by
    simp_rw [mul_left_comm (tone q _ x) (Z y)]
    rw [← mul_sum,orthogonal hq]
    split <;> ring
  simp_rw [he]
  rw [cavg,← sum_filter,← mul_sum,mul_div_assoc]
  rfl

end DF.Fourier
end FourTerm
