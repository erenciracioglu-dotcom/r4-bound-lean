module

public import FourTermBound.DVCubeColumns

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Cubes
namespace Count
open DM
variable {n j l m q : ℕ} {H G : AddSubgroup (Pt j)} {i : Fin j} {x : Pt j}
variable {L : ℕ} {b r : ℝ}

lemma stretch_choices (j : ℕ) (a : ℤ) (hq : 0 < q) (s : Finset ℤ) :
    choices j (s.image fun u => a+q*u) = (choices j s).image (stretch a q) := by
  ext x
  constructor
  · intro hx
    have he := fun e => mem_image.mp (mem_choices.mp hx e)
    choose y hy he' using he
    let z : Col j := fun i => match i with
      | none => y ∅
      | some t => y {t} - y ∅
    have hz : stretch a q z = x := by
      funext i
      cases i with
      | none => simpa only [atFace,sum_empty,add_zero,z,stretch] using he' ∅
      | some t =>
        have h₀ := he' ∅
        have h₁ := he' {t}
        simp [atFace] at h₀ h₁
        change (q:ℤ)*(y {t} - y ∅) = _
        rw [mul_sub]
        linarith only [h₀,h₁]
    refine mem_image.mpr ⟨z,mem_choices.mpr ?_,hz⟩
    intro e
    have h' := (stretch_read a q z e).symm
    rw [hz,← he' e] at h'
    have h₁ := mul_left_cancel₀ (show (q:ℤ) ≠ 0 by exact_mod_cast hq.ne') (add_left_cancel h')
    rw [h₁]
    exact hy _
  intro hx
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  exact mem_choices.mpr fun e => mem_image.mpr ⟨_,mem_choices.mp hz e,(stretch_read _ _ _ _).symm⟩

def indices (j L : ℕ) := choices j (Ico (0:ℤ) (L:ℤ))

lemma axes_count (j : ℕ) (V : Progressions n) (k : Fin n) :
    (choices j (V.axis k)).card = (indices j (V.len k)).card := by
  rw [Progressions.axis,stretch_choices _ _ V.positive,card_image_of_injective _
    (stretch_inj _ V.positive)]
  rfl

lemma upper_count (j L : ℕ) :
    (indices j L).card ≤ (2*L+1)^(j+1) := by
  rw [← pool_size]
  exact card_le_card (choices_pool (s:=Ico (0:ℤ) (L:ℤ)) Subset.rfl _)

lemma lower_count (hj : j ≤ 3) (hL : 0 < L) :
    ((L-1)/4+1)^(j+1) ≤ (indices j L).card := by
  let M := (L-1)/4
  let S := Fintype.piFinset (fun _ : Var j => Icc (0:ℤ) (M:ℤ))
  have hs : S.card = (M+1)^(j+1) := by
    simp [S,Fintype.card_piFinset,Int.card_Icc,Var]
  change (M+1)^(j+1) ≤ _
  rw [← hs]
  apply card_le_card
  intro x hx
  have he := fun i => mem_Icc.mp (Fintype.mem_piFinset.mp hx i)
  apply mem_choices.mpr
  intro s
  have ht : (s.card:ℤ) ≤ 3 := by
    exact_mod_cast (card_le_univ s).trans (by rw [Fintype.card_fin]; exact hj)
  have hu : ∑ i ∈ s, x (some i) ≤ 3*(M:ℤ) := by
    apply (sum_le_sum (s:=s) fun i _ => (he (some i)).2).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right ht (by positivity)
  have hl : 0 ≤ ∑ i ∈ s, x (some i) := sum_nonneg fun i _ => (he _).1
  have hc : 4*M < L := by unfold M; omega
  have hx' := he none
  rw [mem_Ico,atFace]
  omega

lemma present (j : ℕ) (V : Progressions n) : (cubes j V).Nonempty := by
  apply Fintype.piFinset_nonempty.mpr
  intro i
  refine ⟨(fun t => if t = none then V.base i else 0),mem_choices.mpr ?_⟩
  intro e
  simp [atFace,Progressions.axis]
  exact ⟨0,by simp [V.nonempty i]⟩

end Count
end Cubes
end FourTerm
