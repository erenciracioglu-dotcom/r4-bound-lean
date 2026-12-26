module

public import FourTermBound.DVGeometric
public import FourTermBound.DVParityClass

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Rotation

variable {M : ℕ} {S : Finset ℕ} {T : Finset ℤ} {D r t : ℝ}

lemma int_count (ht : T.Nonempty) (h : ∀ i ∈ T, ∀ j ∈ T, (i:ℝ)-j ≤ D) :
    (T.card:ℝ) ≤ D+1 := by
  let a := T.min' ht
  let b := T.max' ht
  have ha : a ∈ T := T.min'_mem _
  have hb : b ∈ T := T.max'_mem _
  have h₁ : T ⊆ Icc a b := fun i hi => mem_Icc.mpr ⟨T.min'_le i hi,T.le_max' i hi⟩
  have h₂ := card_le_card h₁
  rw [Int.card_Icc] at h₂
  have h₃ : a ≤ b := (mem_Icc.mp (h₁ ha)).2
  have h₄ : (T.card:ℝ) ≤ (b:ℝ) - a + 1 := by
    exact_mod_cast (by omega : (T.card:ℤ) ≤ b-a+1)
  linarith only [h₄,h b hb a ha]

lemma nat_count (hs : S.Nonempty)
    (h : ∀ i ∈ S, ∀ j ∈ S, |((i:ℝ)-j)*t| ≤ D) :
    (S.card:ℝ) * |t| ≤ D + |t| := by
  let a := S.min' hs
  let b := S.max' hs
  have ha : a ∈ S := S.min'_mem _
  have hb : b ∈ S := S.max'_mem _
  have h₁ : S ⊆ Icc a b := fun i hi => mem_Icc.mpr ⟨S.min'_le i hi,S.le_max' i hi⟩
  have h₂ := card_le_card h₁
  rw [Nat.card_Icc] at h₂
  have h₃ : a ≤ b := (mem_Icc.mp (h₁ ha)).2
  have h₄ : (S.card:ℝ)+a ≤ (b:ℝ)+1 := by exact_mod_cast (by omega : S.card+a ≤ b+1)
  have h₅ := h b hb a ha
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h₃))] at h₅
  linarith only [h₅,mul_le_mul_of_nonneg_right h₄ (abs_nonneg t)]

/-- A short lift of the step lets us count all possible lifted integers and
the number of inputs giving each lift. The shift in the phase is arbitrary. -/
lemma count_lifts (hs : S.Nonempty) (hM : S ⊆ range M)
    (m : ℕ → ℤ) (h : ∀ i ∈ S, ∀ j ∈ S, |((i:ℝ)-j)*t-(m i - m j:ℝ)| ≤ r) :
    (S.card:ℝ) * |t| ≤ (M*|t| + r + 1) * (r+|t|) := by
  have h₁ : ((S.image m).card:ℝ) ≤ M*|t| + r + 1 := by
    apply int_count (hs.image m)
    intro u hu v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    have he : (i:ℝ)-j ≤ M := (sub_le_self _ (Nat.cast_nonneg _)).trans
      (Nat.cast_le.mpr (mem_range.mp (hM hi)).le)
    have he' : |(i:ℝ)-j| ≤ M := by
      rw [abs_le]
      exact ⟨by linarith only [Nat.cast_nonneg (α:=ℝ) i,
        (show (j:ℝ) ≤ M by exact_mod_cast (mem_range.mp (hM hj)).le)],he⟩
    have ht := mul_le_mul_of_nonneg_right he' (abs_nonneg t)
    rw [← abs_mul] at ht
    linarith only [(abs_le.mp (h i hi j hj)).1,(abs_le.mp ht).2]
  obtain ⟨a,ha,he⟩ := largest_fiber hs m
  let U := S.filter fun i => m i = m a
  have h₂ : (U.card:ℝ)*|t| ≤ r + |t| := by
    apply nat_count (S:=U) ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩
    intro i hi j hj
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    simpa only [hi',hj',sub_self,sub_zero] using h i hi j hj
  have h₃ : (S.card:ℝ) ≤ (S.image m).card * (U.card:ℝ) := by exact_mod_cast he
  apply le_trans (mul_le_mul_of_nonneg_right h₃ (abs_nonneg t))
  rw [mul_assoc]
  exact mul_le_mul h₁ h₂ (by positivity) ((Nat.cast_nonneg _).trans h₁)

end Rotation
end FourTerm
