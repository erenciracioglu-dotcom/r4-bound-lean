module

public import FourTermBound.DVChunkStarts

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DN.Parts
variable {n q M : ℕ}

variable (hM : 100 ≤ M) (hq : 0 < q) (hqM : q ≤ M) (hn : M^4 ≤ n)

variable {x y : ℕ × ℕ} {l : ℕ}

include hq in
lemma pool_size : (pool q l M).card = M*q := by
  have he : Set.InjOn (start q l) (↑((range M) ×ˢ (range q)) : Set (ℕ × ℕ)) := by
    intro x hx y hy h
    apply separate (l:=l) hq (mem_range.mp (mem_product.mp hx).2)
      (mem_range.mp (mem_product.mp hy).2)
    · rw [h,sub_self]; exact dvd_zero _
    · rw [h]; omega
    rw [h]; omega
  rw [pool,card_image_of_injOn he,card_product,card_range,card_range]

lemma pool_sep {r s : ℕ} (hr : r ∈ pool q l M) (hs : s ∈ pool q l M)
    (hd : (q:ℤ) ∣ (r:ℤ)-s) (hl : r ≤ s + q*l) (hu : s ≤ r + q*l) : r = s := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hs
  have h₁ := mem_range.mp (mem_product.mp hx).2
  have h₂ := mem_range.mp (mem_product.mp hy).2
  rw [separate (by omega) h₁ h₂ hd hl hu]

lemma pool_fit {r : ℕ} (hr : r ∈ pool q l M) :
    q ≤ r ∧ r + q*l ≤ M*q*(l+2) := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
  obtain ⟨h₁,h₂⟩ := mem_product.mp hx
  replace h₁ := mem_range.mp h₁
  replace h₂ := mem_range.mp h₂
  constructor
  · exact (Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_add_right _ _)
  have hi := Nat.mul_le_mul_right (q*(l+1)) (show x.1+1 ≤ M by omega)
  have hu := Nat.le_mul_of_pos_left q (show 0 < M by omega)
  unfold start
  nlinarith only [hi,h₂,hu]

def size (n q M : ℕ) := n/(M*q) - 2

include hM hq hqM hn
omit hq in
lemma room : 3*(M*q)*M ≤ n := by
  apply le_trans _ hn
  calc
    3*(M*q)*M ≤ 3*(M*M)*M := by gcongr
    _ = 3*M^3 := by ring
    _ ≤ M*M^3 := by gcongr;omega
    _ = M^4 := by ring

lemma size_bounds :
    0 < size n q M ∧ M*q*(size n q M + 2) ≤ n ∧ n < M*q*(size n q M + 3) := by
  have ht := room hM hqM hn
  have h₁ : 0 < M*q := by positivity
  have hk : 3 ≤ n/(M*q) :=
    (Nat.le_div_iff_mul_le h₁).mpr ((Nat.le_mul_of_pos_right _ (by omega)).trans ht)
  have he : size n q M + 2 = n/(M*q) := by unfold size; omega
  refine ⟨by unfold size;omega,?_,?_⟩
  · rw [he]; exact Nat.mul_div_le _ _
  rw [show size n q M + 3 = n/(M*q)+1 by omega,mul_comm]
  exact (Nat.div_lt_iff_lt_mul h₁).mp (Nat.lt_succ_self _)

end DN.Parts
end FourTerm
