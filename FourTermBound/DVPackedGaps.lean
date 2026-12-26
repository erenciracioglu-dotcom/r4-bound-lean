module

public import FourTermBound.DVAffineRoute

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DI.Sample
namespace DD
variable {s : Finset ℤ} {K U d q j h : ℕ} {θ c δ r : ℝ} {z : ℤ}

/-- For any step d short enough, two good points collide after
translating K copies by multiples of d. -/
theorem packed (hs : s ⊆ band U) (hd : K*d < 2*U+1)
    (hk : 2*(2*U+1) ≤ K*s.card) :
    ∃ q : ℕ, 0 < q ∧ q ≤ K ∧ ∃ x ∈ s, ∃ y ∈ s, x-y = (q:ℤ)*d := by
  let A := range K ×ˢ s
  let B := Icc (-(U:ℤ)) ((U:ℤ)+(K:ℤ)*d)
  let F := fun a : ℕ × ℤ => a.2 + (a.1:ℤ)*d
  have into (a : ℕ × ℤ) (ha : a ∈ A) : F a ∈ B := by
    obtain ⟨hi,hx⟩ := mem_product.mp ha
    have h₀ := mem_Icc.mp (hs hx)
    have h₁ : (a.1:ℤ) ≤ K := by exact_mod_cast (mem_range.mp hi).le
    have h₂ := mul_le_mul_of_nonneg_right h₁ (Int.natCast_nonneg d)
    have h₃ : 0 ≤ (a.1:ℤ)*d := by positivity
    exact mem_Icc.mpr ⟨by unfold F; linarith,by unfold F; linarith⟩
  have hlt : B.card < A.card := by
    rw [show A.card = K*s.card by simp [A]]
    unfold B
    rw [Int.card_Icc]
    have hd' : (K:ℤ)*d < 2*U+1 := by exact_mod_cast hd
    omega
  obtain ⟨a,ha,b,hb,hn,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hlt into
  obtain ⟨hia,hxa⟩ := mem_product.mp ha
  obtain ⟨hib,hxb⟩ := mem_product.mp hb
  have h₁ := mem_range.mp hia
  have h₂ := mem_range.mp hib
  unfold F at he
  rcases lt_trichotomy a.1 b.1 with h|h|h
  · refine ⟨b.1-a.1,by omega,by omega,a.2,hxa,b.2,hxb,?_⟩
    rw [Nat.cast_sub h.le,sub_mul]
    linarith only [he]
  · rw [h] at he
    exact False.elim (hn (Prod.ext h (add_right_cancel he)))
  refine ⟨a.1-b.1,by omega,by omega,b.2,hxb,a.2,hxa,?_⟩
  rw [Nat.cast_sub h.le,sub_mul]
  linarith only [he]

end DD
end FourTerm
