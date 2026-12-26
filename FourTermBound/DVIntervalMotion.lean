module

public import FourTermBound.DVCMean
public import FourTermBound.DVRedraw

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DM
variable {α ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem motion [DecidableEq α] (s : Finset α) (f : α → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (σ : α → α) (hi : Function.Injective σ) :
    ‖cavg s (fun x => f (σ x)) - cavg s f‖ ≤ 2 * avg s
      (fun x => if σ x ∉ s then 1 else 0) := by
  let t := s.image σ
  have hc : t.card = s.card := card_image_of_injective s hi
  have hd : (t \ s).card = (s.filter fun x => σ x ∉ s).card := by
    have hh : t \ s = (s.filter fun x => σ x ∉ s).image σ := by
      ext y
      simp only [t,mem_sdiff,mem_image,mem_filter]
      constructor
      · rintro ⟨⟨x,hx,rfl⟩,he⟩
        exact ⟨x,⟨hx,he⟩,rfl⟩
      · rintro ⟨x,⟨hx,he⟩,rfl⟩
        exact ⟨⟨x,hx,rfl⟩,he⟩
    rw [hh,card_image_of_injective _ hi]
  have split (u v : Finset α) :
      ∑ x ∈ u, f x = ∑ x ∈ u \ v, f x + ∑ x ∈ u ∩ v, f x := by
    have hh : u \ (u ∩ v) = u \ v := by ext; simp
    rw [← hh,sum_sdiff inter_subset_left]
  have bound (u : Finset α) : ‖∑ x ∈ u, f x‖ ≤ (u.card:ℝ) := by
    apply (norm_sum_le _ _).trans
    simpa using (sum_le_sum (s:=u) (fun x _ => hf x))
  have he : ‖(∑ x ∈ t, f x) - ∑ x ∈ s, f x‖ ≤ 2*((t \ s).card:ℝ) := by
    rw [split t s,split s t,inter_comm s t,add_sub_add_right_eq_sub]
    apply (norm_sub_le _ _).trans
    convert add_le_add (bound (t \ s)) (bound (s \ t)) using 1
    rw [card_sdiff_comm hc,two_mul]
  rw [cavg,cavg,← sub_div,← sum_image hi.injOn,norm_div,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) s.card),avg,
    ← sum_filter,sum_const,nsmul_eq_mul,mul_one,← mul_div_assoc,← hd]
  exact div_le_div_of_nonneg_right he (by positivity)

lemma ends (l r v : ℤ) :
    ((Icc l r).filter fun z => z+v ∉ Icc l r).card ≤ v.natAbs := by
  by_cases h : 0 ≤ v
  · have hs : ((Icc l r).filter fun z => z+v ∉ Icc l r) ⊆ Ioc (r-v) r := by
      intro z hz
      simp only [mem_filter,mem_Icc,mem_Ioc] at *
      omega
    apply (card_le_card hs).trans
    rw [Int.card_Ioc]
    omega
  · have hs : ((Icc l r).filter fun z => z+v ∉ Icc l r) ⊆ Ico l (l-v) := by
      intro z hz
      simp only [mem_filter,mem_Icc,mem_Ico] at *
      omega
    apply (card_le_card hs).trans
    rw [Int.card_Ico]
    omega

end DM
end FourTerm
