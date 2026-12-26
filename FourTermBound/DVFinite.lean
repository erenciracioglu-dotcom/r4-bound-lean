module

public import FourTermBound.DVBox

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


def avg {α : Type} (s : Finset α) (f : α → ℝ) := (∑ x ∈ s, f x)/(s.card:ℝ)

namespace avg
variable {α β : Type} {s : Finset α} {f g : α → ℝ} {a : ℝ}

lemma congr (h : ∀ x ∈ s, f x = g x) : avg s f = avg s g :=
  congrArg (fun t : ℝ => t/s.card) (sum_congr rfl h)

lemma mono (h : ∀ x ∈ s, f x ≤ g x) : avg s f ≤ avg s g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg _)

lemma nonneg (h : ∀ x ∈ s, 0 ≤ f x) : 0 ≤ avg s f :=
  div_nonneg (sum_nonneg h) (Nat.cast_nonneg _)

lemma const (hs : s.Nonempty) (a : ℝ) : avg s (fun _ => a) = a := by
  have ht : (s.card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hs).ne'
  rw [avg,sum_const,nsmul_eq_mul,mul_comm,mul_div_cancel_right₀ _ ht]

lemma add (s : Finset α) (f g : α → ℝ) :
    avg s (fun x => f x + g x) = avg s f + avg s g := by
  rw [avg,avg,avg,sum_add_distrib,add_div]

lemma sub (s : Finset α) (f g : α → ℝ) :
    avg s (fun x => f x - g x) = avg s f - avg s g := by
  rw [avg,avg,avg,sum_sub_distrib,sub_div]

lemma mul (s : Finset α) (f : α → ℝ) (a : ℝ) :
    avg s (fun x => a * f x) = a * avg s f := by
  rw [avg,avg,← mul_sum,mul_div_assoc]

lemma mul_right (s : Finset α) (f : α → ℝ) (a : ℝ) :
    avg s (fun x => f x * a) = avg s f * a := by
  rw [avg,avg,← sum_mul,div_mul_eq_mul_div]

lemma commute (s : Finset α) (t : Finset β) (f : α → β → ℝ) :
    avg s (fun x => avg t (f x)) = avg t (fun y => avg s (fun x => f x y)) := by
  simp only [avg,div_eq_mul_inv,← sum_mul]
  rw [sum_comm, mul_right_comm]

lemma commute_sum (s : Finset α) (t : Finset β) (f : α → β → ℝ) :
    (∑ x ∈ s, avg t (f x)) = avg t (fun y => ∑ x ∈ s, f x y) := by
  simp only [avg,div_eq_mul_inv,← sum_mul]
  rw [sum_comm]

lemma select (h : a < avg s f) (hs : s.Nonempty) : ∃ x ∈ s, a < f x := by
  by_contra! k
  exact (not_le_of_gt h) ((mono k).trans (const hs a).le)

lemma bound (hs : s.Nonempty) (h : ∀ x ∈ s, f x ≤ a) : avg s f ≤ a :=
  (mono h).trans (const hs a).le

lemma abs_le_avg (s : Finset α) (f : α → ℝ) :
    |avg s f| ≤ avg s (fun x => |f x|) := by
  rw [avg,avg,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) s.card)]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

lemma abs_le (hs : s.Nonempty) (h : ∀ x ∈ s, |f x| ≤ a) : |avg s f| ≤ a :=
  (abs_le_avg s f).trans (bound hs h)

lemma pos_iff (hs : s.Nonempty) : 0 < avg s f ↔ 0 < ∑ x ∈ s, f x := by
  have h : 0 < (s.card:ℝ) := by exact_mod_cast card_pos.mpr hs
  rw [avg,lt_div_iff₀ h,zero_mul]

lemma split (p : Prop) [Decidable p] (s : Finset α) (f g : α → ℝ) :
    avg s (fun x => if p then f x else g x) = if p then avg s f else avg s g := by
  by_cases h : p <;> simp only [h,ite_true,ite_false]

end avg

lemma sum_pos_select {α : Type} {s : Finset α} {f : α → ℝ}
    (h : 0 < ∑ x ∈ s, f x) : ∃ x ∈ s, 0 < f x := by
  by_contra! k
  exact (not_le_of_gt h) (sum_nonpos k)

lemma positive_part {α β : Type} {s : Finset α} {f : α → ℝ}
    (h : 0 < ∑ x ∈ s, f x) (key : α → β) :
    ∃ b, 0 < ∑ x ∈ s, if key x = b then f x else 0 := by
  have e : (∑ b ∈ s.image key, ∑ x ∈ s, if key x = b then f x else 0) = ∑ x ∈ s, f x := by
    rw [sum_comm]
    refine sum_congr rfl fun x hx => ?_
    simp [mem_image_of_mem key hx]
  obtain ⟨b,_,hb⟩ := sum_pos_select (h.trans_eq e.symm)
  exact ⟨b,hb⟩

end FourTerm
