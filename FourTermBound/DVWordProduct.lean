module

public import FourTermBound.DVDeckHit

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace FiberSum.Split.Whole
open scoped ENNReal
variable {β σ : Type} [Fintype β]

def independent (pool : β → Finset σ) (price : β → σ → ℝ) (s : β → σ) :=
  if s ∈ Fintype.piFinset pool then ENNReal.ofReal (∏ i, price i (s i)) else 0

theorem product_test (ok : β → Prop) [DecidablePred ok] (f : β → ℝ) :
    (∏ i, (if ok i then f i else 0)) = if ∀ i, ok i then ∏ i, f i else 0 := by
  split
  next h => simp [h]
  next h =>
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

variable {pool : β → Finset σ} {price : β → σ → ℝ}

theorem total_test (hp : ∀ i x, 0 ≤ price i x) (ok : β → σ → Prop) [∀ i x, Decidable (ok i x)] :
    weighted (independent pool price) (fun s => ∀ i, ok i (s i)) =
      ENNReal.ofReal (∏ i, ∑ x ∈ pool i, price i x * if ok i x then 1 else 0) := by
  rw [weighted,tsum_eq_sum (s:=Fintype.piFinset pool),prod_univ_sum]
  · have hn (s : β → σ) (_ : s ∈ Fintype.piFinset pool) :
        0 ≤ ∏ i, price i (s i) * if ok i (s i) then 1 else 0 :=
      prod_nonneg fun i _ => mul_nonneg (hp i _) (by split <;> simp)
    rw [ENNReal.ofReal_sum_of_nonneg hn]
    refine sum_congr rfl fun s hs => ?_
    rw [independent,ite_eq_left hs]
    simp only [mul_ite,mul_one,mul_zero]
    rw [product_test (fun i => ok i (s i)) (fun i => price i (s i))]
    split <;> simp
  intro s hs
  simp [independent,hs]

theorem independent_total (hp : ∀ i x, 0 ≤ price i x) (ht : ∀ i, ∑ x ∈ pool i, price i x = 1) :
    ∑' s, independent pool price s = 1 := by
  simpa [weighted,ht] using total_test (pool:=pool) hp (fun _ _ => True)

end FiberSum.Split.Whole
end FourTerm
