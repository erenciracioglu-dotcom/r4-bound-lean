module

public import FourTermBound.DVCMean
public import FourTermBound.DVLinearCut

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace Box
variable {I : Box}

def top (I : Box) (i : Fin I.n) := I.sites.filter fun x => x i + 1 = (I.H i:ℤ)

theorem top_card (I : Box) (i : Fin I.n) : (I.top i).card * I.H i ≤ I.sites.card := by
  let s := I.top i ×ˢ Ico (0:ℤ) (I.H i:ℤ)
  let put := fun p : Pt I.n × ℤ => Function.update p.1 i p.2
  have h : s.card = (I.top i).card * I.H i := by simp [s,card_product,Int.card_Ico]
  rw [← h]
  apply card_le_card_of_injOn put
  · intro p hp
    obtain ⟨h₁,h₂⟩ := mem_product.mp hp
    rw [mem_coe,I.mem]
    intro j
    by_cases h : j = i
    · simpa [put,h] using mem_Ico.mp h₂
    · simpa [put,h] using (I.mem _).mp (mem_filter.mp h₁).1 j
  · intro p hp q hq e
    have h₁ := (mem_filter.mp (mem_product.mp hp).1).2
    have h₂ := (mem_filter.mp (mem_product.mp hq).1).2
    apply Prod.ext
    · funext j
      by_cases he : j = i
      · subst j
        omega
      · simpa [put,he] using congrFun e j
    · simpa [put] using congrFun e i

def rotate (I : Box) (i : Fin I.n) (x : Pt I.n) : Pt I.n := fun j =>
  if j = i then (if x i+1 = I.H i then 0 else x i+1) else x j

lemma rotate_into (I : Box) (i : Fin I.n) : Set.MapsTo (I.rotate i) I.sites I.sites := by
  intro x hx
  rw [mem_coe,I.mem]
  intro j
  have h := (I.mem _).mp hx j
  by_cases hj : j = i
  · subst j
    have he := I.pos i
    simp only [rotate,ite_true]
    split <;> omega
  · simpa only [rotate,ite_eq_right hj] using h

lemma rotate_inj (I : Box) (i : Fin I.n) : Set.InjOn (I.rotate i) I.sites := by
  intro x hx y hy he
  funext j
  have h := congrFun he j
  by_cases hj : j = i
  · subst j
    have h₁ := (I.mem _).mp hx i
    have h₂ := (I.mem _).mp hy i
    simp only [rotate,ite_true] at h
    split_ifs at h <;> omega
  · simpa only [rotate,ite_eq_right hj] using h

lemma rotate_sum (I : Box) (i : Fin I.n) (f : Pt I.n → ℂ) :
    ∑ x ∈ I.sites, f (I.rotate i x) = ∑ x ∈ I.sites, f x := by
  have h : I.sites.image (I.rotate i) = I.sites :=
    eq_of_subset_of_card_le (image_subset_iff.mpr (I.rotate_into i))
      (by rw [card_image_of_injOn (I.rotate_inj i)])
  rw [← sum_image (I.rotate_inj i),h]

lemma unit_shift (I : Box) (i : Fin I.n) (f : Pt I.n → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖cavg I.sites (fun x => f (x+axis i)) - cavg I.sites f‖ ≤ 2/(I.H i:ℝ) := by
  have he (x : Pt I.n) (_hx : x ∈ I.sites) :
      ‖f (x+axis i) - f (I.rotate i x)‖ ≤ if x i + 1 = (I.H i:ℤ) then 2 else 0 := by
    split
    · apply (norm_sub_le _ _).trans
      linarith only [hf (x+axis i),hf (I.rotate i x)]
    next h =>
      have e : I.rotate i x = x+axis i := by
        funext j
        by_cases hj : j = i <;> simp [rotate,hj,h,axis]
      simp [e]
  have hh : 0 < (I.H i:ℝ) := by exact_mod_cast I.pos i
  have hs := I.real_card
  have h := (cavg.norm_le_avg I.sites (fun x => f (x+axis i)-f (I.rotate i x))).trans
    (avg.mono he)
  rw [cavg.sub,show cavg I.sites (fun x => f (I.rotate i x)) = cavg I.sites f by
    rw [cavg,cavg,rotate_sum]] at h
  apply h.trans
  rw [avg,← sum_filter,sum_const,nsmul_eq_mul,div_le_div_iff₀ hs hh,mul_right_comm,mul_comm 2]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast I.top_card i) (by norm_num)

lemma move_shift (I : Box) (i : Fin I.n) (h : ℕ) (f : Pt I.n → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖cavg I.sites (fun x => f (x+h • axis i)) - cavg I.sites f‖ ≤ 2*h/(I.H i:ℝ) := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hs := I.unit_shift i (fun x => f (x+h • axis i)) (fun x => hf _)
    simp only [add_assoc,← succ_nsmul'] at hs
    apply (norm_sub_le_norm_sub_add_norm_sub _
      (cavg I.sites (fun x => f (x+h • axis i))) _).trans
    apply le_trans (add_le_add hs ih)
    rw [Nat.cast_succ,← add_div]
    exact le_of_eq (by ring)

end Box
end FourTerm
