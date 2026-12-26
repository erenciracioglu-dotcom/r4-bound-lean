module

public import FourTermBound.DVDGSpread
public import FourTermBound.DVSmoothedPower

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open scoped ComplexConjugate
namespace DG
variable {G : Type} [AddCommGroup G] [Fintype G]



variable {α β : Type} {s : Finset α} {t : Finset β} {v : β → α → G} {δ L ε : ℝ}

omit [Fintype G] [AddCommGroup G] in
lemma second (hs : s.Nonempty) (f : α → ℝ) :
    (avg s f)^2 ≤ avg s (fun x => (f x)^2) := by
  have he := avg.nonneg (s:=s) (fun i _ => sq_nonneg (f i - avg s f))
  simp only [sub_sq,avg.add,avg.sub,avg.mul_right,avg.mul,avg.const hs] at he
  linarith only [he]

omit [Fintype G] [AddCommGroup G] in
lemma second_c (hs : s.Nonempty) (f : α → ℂ) :
    ‖cavg s f‖^2 ≤ avg s (fun x => ‖f x‖^2) :=
  (pow_le_pow_left₀ (norm_nonneg _) (cavg.norm_le_avg _ _) _).trans (second hs _)

omit [AddCommGroup G] in
lemma spectral_sum {a w u : G → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hs : ∑ i, a i ≤ 1) (he : ∀ i, a i ≤ ε^2)
    (hu : ∑ i, (u i)^2 ≤ L^2) (hw : ∀ i, w i ≤ δ + u i)
    (hε : 0 ≤ ε) (hL : 0 ≤ L) (hδ : 0 ≤ δ) :
    ∑ i, a i * w i ≤ δ + ε * L := by
  have h₂ : ∑ i, (a i)^2 ≤ ε^2 := by
    apply le_trans _ (mul_le_of_le_one_left (sq_nonneg _) hs)
    rw [sum_mul]
    exact sum_le_sum fun i _ => by rw [sq]; exact mul_le_mul_of_nonneg_left (he i) (ha i)
  have hx : ∑ i, a i * u i ≤ ε * L := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (mul_nonneg hε hL)
    rw [mul_pow]
    exact (sum_mul_sq_le_sq_mul_sq univ a u).trans
      (mul_le_mul h₂ hu (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
  apply (sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (hw i) (ha i)).trans
  simp only [mul_add,sum_add_distrib,← sum_mul]
  exact add_le_add (mul_le_of_le_one_left hδ hs) hx

end DG
end FourTerm
