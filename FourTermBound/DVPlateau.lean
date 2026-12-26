module

public import FourTermBound.DVSetup

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


open Grid Smoothing Local
namespace DT
variable {d a : ℕ} {x y r L : ℝ}

def clip (x : ℝ) := max 0 (min x 1)

lemma clip_cap (x : ℝ) : 0 ≤ clip x ∧ clip x ≤ 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_right _ _)⟩

lemma clip_zero (h : x ≤ 0) : clip x = 0 := max_eq_left ((min_le_left _ _).trans h)

lemma clip_one (h : 1 ≤ x) : clip x = 1 := by simp [clip,min_eq_right h]

lemma clip_side (hr : 0 ≤ r) (h : x ≤ y+r) : clip x ≤ clip y + r := by
  apply max_le (add_nonneg (clip_cap _).1 hr)
  by_cases h₁ : y ≤ 1
  · have h₂ : y ≤ clip y := by unfold clip;rw [min_eq_left h₁];exact le_max_right _ _
    exact (min_le_left _ _).trans (h.trans (add_le_add_left h₂ _))
  rw [clip_one (le_of_not_ge h₁)]
  exact (min_le_right _ _).trans (le_add_of_nonneg_right hr)

lemma clip_lip (x y : ℝ) : |clip x - clip y| ≤ |x-y| := by
  have h := abs_le.mp (le_refl |x-y|)
  exact abs_le.mpr ⟨by linarith only [clip_side (x:=y) (y:=x) (abs_nonneg (x-y)) (by linarith only [h])],
    by linarith only [clip_side (x:=x) (y:=y) (abs_nonneg (x-y)) (by linarith only [h])]⟩

lemma lip_product (f : Fin a → Vec d → ℝ) (hc : ∀ i b, 0 ≤ f i b ∧ f i b ≤ 1)
    (hl : ∀ i, Lip (f i) L) :
    Lip (fun b => ∏ i, f i b) (a*L) := by
  intro x y r hr h
  have he := prod_close univ _ _ (fun i => hc i x) (fun i => hc i y) (fun i => hl i x y r hr h)
  simpa only [card_univ,Fintype.card_fin,mul_assoc] using he

/-- A chart cutoff in normalized units, one on the inner quarter. -/
def cutoff (b : Vec d) := ∏ i, clip (2 - 4*|b i|)

lemma cutoff_cap (b : Vec d) : 0 ≤ cutoff b ∧ cutoff b ≤ 1 :=
  prod_cap _ _ fun _ => clip_cap _

lemma cutoff_stop {b : Vec d} (h : cutoff b ≠ 0) (i : Fin d) : |b i| ≤ 1/2 := by
  by_contra! ht
  exact h (prod_eq_zero (mem_univ i) (clip_zero (by linarith only [ht])))

lemma cutoff_flat {b : Vec d} (h : ∀ i, |b i| ≤ 1/4) : cutoff b = 1 :=
  prod_eq_one fun i _ => clip_one (by linarith only [h i])

lemma cutoff_lip : Lip (cutoff (d:=d)) (d*4) := by
  apply lip_product _ (fun _ _ => clip_cap _)
  intro i b b' r _ hr
  apply (clip_lip _ _).trans
  rw [sub_sub_sub_cancel_left,← mul_sub,abs_mul,abs_sub_comm |b' i| |b i|]
  exact mul_le_mul (by norm_num) ((abs_abs_sub_abs_le_abs_sub _ _).trans (hr i))
    (abs_nonneg _) (by norm_num)

lemma lip_shape {E : Fin a → Vec d → ℝ} (z : Vec a) (hr : 0 < r) (he : ∀ i, Lip (E i) L) :
    Lip (fun b => shape r (fun i => E i b - z i)) (a*(L/r)) := by
  apply lip_product _ (fun _ _ => tent_range hr _)
  intro i b b' t ht h
  apply (tent_lip hr _ _).trans
  rw [sub_sub_sub_cancel_right,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (he i b b' t ht h) hr.le

end DT
end FourTerm
