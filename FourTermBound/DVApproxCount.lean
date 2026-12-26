module

public import FourTermBound.DVPairInverse

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DJ
open Grid Smoothing
variable {n a l d k C : ℕ} {b : ℝ} {R : Blocks n a l} {U : Progressions n}
  {F : Test d k} {g : Orbit n d k} {N : Vec a} {M : Fin a → ℕ}

variable {S : Finset ℤ} {w : ℝ} {m : ℕ} {v : ℤ}

lemma span_bound {A : ℝ} (hw : 100 ≤ w) (ha : 0 ≤ A)
    (hs : S.Nonempty) (h : ∀ i ∈ S, ∀ j ∈ S, (i:ℝ)-j ≤ 2*exp A) :
    (S.card:ℝ) ≤ exp (A+w) := by
  apply (Rotation.int_count hs h).trans
  rw [exp_add]
  have h₁ := one_le_exp ha
  have h₂ : 3 ≤ exp w := by linarith only [hw,add_one_le_exp w]
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (exp_pos A).le]

lemma bounded_count {α : Type} {T : Finset α} (f : α → ℤ) (hw : 100 ≤ w) (ht : T.Nonempty)
    (h : ∀ i ∈ T, |(f i:ℝ)| ≤ exp (16*w)) :
    ((T.image f).card:ℝ) ≤ exp (17*w) := by
  rw [show 17*w = 16*w+w by ring]
  apply span_bound hw (by linarith only [hw]) (ht.image f)
  intro i hi j hj
  obtain ⟨i,hi₀,rfl⟩ := mem_image.mp hi
  obtain ⟨j,hj₀,rfl⟩ := mem_image.mp hj
  linarith only [(abs_le.mp (h i hi₀)).2,(abs_le.mp (h j hj₀)).1]

def Within (m : ℕ) (v i : ℤ) (w : ℝ) (q z : ℤ) :=
  1 ≤ (q:ℝ) ∧ |(q:ℝ)| ≤ exp (16*w) ∧ |(z:ℝ)| ≤ exp (16*w) ∧
    |(q:ℝ)*((i:ℝ)-v) - m*z| ≤ exp (15*w)

lemma shared_count {q z : ℤ} (hw : 100 ≤ w) (hs : S.Nonempty)
    (h : ∀ i ∈ S, Within m v i w q z) : (S.card:ℝ) ≤ exp (16*w) := by
  rw [show 16*w = 15*w+w by ring]
  apply span_bound hw (by linarith only [hw]) hs
  intro i hi j hj
  have hq := (h i hi).1
  have he : (q:ℝ)*((i:ℝ)-j) ≤ 2*exp (15*w) := by
    linarith only [(abs_le.mp (h i hi).2.2.2).2,(abs_le.mp (h j hj).2.2.2).1]
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hq)
  exact he.trans (le_mul_of_one_le_left (by positivity) hq)

theorem within_count (hw : 100 ≤ w) (h : ∀ i ∈ S, ∃ q z, Within m v i w q z) :
    (S.card:ℝ) ≤ exp (50*w) := by
  rcases S.eq_empty_or_nonempty with rfl|hs
  · simp [(exp_pos _).le]
  choose! q z hz using h
  obtain ⟨i,hi,hi'⟩ := largest_fiber hs q
  let T := S.filter fun j => q j = q i
  have ht : T.Nonempty := ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
  obtain ⟨j,hj,hj'⟩ := largest_fiber ht z
  let W := T.filter fun k => z k = z j
  have hw' : W.Nonempty := ⟨j,mem_filter.mpr ⟨hj,rfl⟩⟩
  have h₁ := bounded_count q hw hs (fun i hi => (hz i hi).2.1)
  have h₂ := bounded_count z hw ht (fun j hj => (hz j (mem_filter.mp hj).1).2.2.1)
  have h₃ : (W.card:ℝ) ≤ exp (16*w) := by
    apply shared_count (m:=m) (v:=v) (q:=q i) (z:=z j) hw hw'
    intro k hk
    obtain ⟨hk,hz'⟩ := mem_filter.mp hk
    obtain ⟨hk,hq'⟩ := mem_filter.mp hk
    rw [← hz',← hq']
    exact hz _ hk
  have h₄ : (T.card:ℝ) ≤ exp (17*w)*exp (16*w) := by
    apply le_trans (Nat.cast_le.mpr hj')
    rw [Nat.cast_mul]
    exact mul_le_mul h₂ h₃ (Nat.cast_nonneg _) (exp_pos _).le
  apply le_trans (Nat.cast_le.mpr hi')
  rw [Nat.cast_mul]
  apply le_trans (mul_le_mul h₁ h₄ (Nat.cast_nonneg _) (exp_pos _).le)
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith only

end DJ
end FourTerm
