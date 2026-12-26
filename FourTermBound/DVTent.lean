module

public import FourTermBound.DVFinite
public import FourTermBound.DVModulus

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid

namespace Smoothing

def tent (r t : ℝ) := max 0 (1-|t|/r)

lemma tent_range {r : ℝ} (hr : 0 < r) (t : ℝ) : 0 ≤ tent r t ∧ tent r t ≤ 1 := by
  unfold tent
  exact ⟨le_max_left _ _,max_le zero_le_one
    (sub_le_self _ (div_nonneg (abs_nonneg _) hr.le))⟩

lemma tent_off {r t : ℝ} (hr : 0 < r) (ht : r ≤ |t|) : tent r t = 0 := by
  unfold tent
  exact max_eq_left (sub_nonpos.mpr ((le_div_iff₀ hr).mpr (by simpa using ht)))

lemma tent_lip {r : ℝ} (hr : 0 < r) (x y : ℝ) :
    |tent r x - tent r y| ≤ |x-y|/r := by
  have h : |(1-|x|/r) - (1-|y|/r)| ≤ |x-y|/r := by
    rw [sub_sub_sub_cancel_left,← sub_div,abs_div, abs_of_pos hr]
    rw [abs_sub_comm |y| |x|]
    exact div_le_div_of_nonneg_right (abs_abs_sub_abs_le_abs_sub x y) hr.le
  have h₀ := div_nonneg (abs_nonneg (x-y)) hr.le
  unfold tent
  rw [abs_le] at h ⊢
  rcases le_total 0 (1-|x|/r) with hx|hx <;> rcases le_total 0 (1-|y|/r) with hy|hy
  · rw [max_eq_right hx,max_eq_right hy]; exact h
  · rw [max_eq_right hx,max_eq_left hy]; constructor <;> linarith
  · rw [max_eq_left hx,max_eq_right hy]; constructor <;> linarith
  · rw [max_eq_left hx,max_eq_left hy]; constructor <;> linarith

def Matches {d : ℕ} (q : ℕ) (b z : Pt d) : Prop := ∀ i, (q:ℤ) ∣ b i-z i

def shifts (s r : ℝ) (q : ℕ) : Finset ℤ :=
  (Icc ⌈-(r*s)⌉ ⌊r*s⌋).filter (fun j => (q:ℤ) ∣ j)

lemma mem_shifts {s r : ℝ} {q : ℕ} {i : ℤ} :
    i ∈ shifts s r q ↔ |(i:ℝ)| ≤ r*s ∧ (q:ℤ) ∣ i := by
  simp only [shifts,mem_filter,mem_Icc,Int.ceil_le,Int.le_floor,abs_le]

def boxShifts {d : ℕ} (S : Vec d) (r : ℝ) (q : ℕ) : Finset (Pt d) :=
  Fintype.piFinset fun i => shifts (S i) r q

def shape {d : ℕ} (r : ℝ) (y : Vec d) := ∏ i, tent r (y i)
def mask {d : ℕ} (S : Vec d) (r : ℝ) (h : Pt d) := shape r (fun i => h i / S i)
def normal {d : ℕ} (S : Vec d) (r : ℝ) (q : ℕ) :=
  ∑ h ∈ boxShifts S r q, mask S r h

variable {d : ℕ} {r : ℝ} {S : Vec d} {q : ℕ}

lemma prod_mono {α : Type} (s : Finset α) (f g : α → ℝ) (hf : ∀ i, 0 ≤ f i)
    (h : ∀ i, f i ≤ g i) : (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi]
    exact mul_le_mul (h i) ih (prod_nonneg fun i _ => hf i) ((hf i).trans (h i))

lemma prod_cap {α : Type} (s : Finset α) (f : α → ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    0 ≤ (∏ i ∈ s, f i) ∧ (∏ i ∈ s, f i) ≤ 1 :=
  ⟨prod_nonneg fun i _ => (hf i).1, by
    simpa using prod_mono s f (fun _ => 1) (fun i => (hf i).1) (fun i => (hf i).2)⟩

lemma prod_close {α : Type} (s : Finset α) (f g : α → ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1)
    (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1) {a : ℝ} (h : ∀ i, |f i - g i| ≤ a) :
    |(∏ i ∈ s, f i) - ∏ i ∈ s, g i| ≤ s.card*a := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,card_insert_of_notMem hi,Nat.cast_succ,add_mul,one_mul,add_comm _ a]
    exact Local.product_lip (hf i) (prod_cap s _ hg) (h i) ih

theorem shape_range (hr : 0 < r) (b : Vec d) : 0 ≤ shape r b ∧ shape r b ≤ 1 :=
  prod_cap univ _ (fun _ => tent_range hr _)

theorem mask_support (hs : ∀ i, 0 < S i) (hr : 0 < r) {h : Pt d}
    (hm : mask S r h ≠ 0) (i : Fin d) : |(h i:ℝ)| ≤ r*S i := by
  by_contra! ht
  apply hm
  apply prod_eq_zero (mem_univ i)
  apply tent_off hr
  rw [abs_div,abs_of_pos (hs i),le_div_iff₀ (hs i)]
  exact ht.le

theorem single_lower {s : ℝ} (hs : 0 < s) (hr : 0 < r) (hq : 0 < q) :
    s * (r/(4*q)) ≤ ∑ h ∈ shifts s r q, tent r (h/s) := by
  have hq' : 0 < (q:ℝ) := by positivity
  let m := ⌊r*s/(2*q)⌋₊
  let V := (Icc (0:ℤ) (m:ℤ)).image (fun i => (q:ℤ)*i)
  have bound (h : ℤ) (hh : h ∈ V) : |(h:ℝ)| ≤ r*s/2 ∧ (q:ℤ) ∣ h := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hh
    have g := mem_Icc.mp hi
    have hu : (i:ℝ) ≤ r*s/(2*q) :=
      (by exact_mod_cast g.2 : (i:ℝ) ≤ (m:ℝ)).trans (Nat.floor_le (by positivity))
    have hn : 0 ≤ (i:ℝ) := by exact_mod_cast g.1
    rw [Int.cast_mul,Int.cast_natCast,abs_of_nonneg (mul_nonneg hq'.le hn)]
    exact ⟨by linarith only [(le_div_iff₀ (by positivity)).mp hu],dvd_mul_right _ _⟩
  have ha : V ⊆ shifts s r q := by
    intro h hh
    have g := bound h hh
    exact mem_shifts.mpr ⟨by linarith only [g.1,mul_pos hr hs],g.2⟩
  have hc : V.card = m+1 := by
    unfold V
    rw [card_image_of_injective _ (mul_right_injective₀ (by omega : (q:ℤ) ≠ 0)),Int.card_Icc]
    omega
  calc
    _ ≤ ∑ _h ∈ V, (1:ℝ)/2 := by
      rw [sum_const,nsmul_eq_mul,hc,Nat.cast_add,Nat.cast_one]
      have h : r*s/(2*q) < (m:ℝ)+1 := Nat.lt_floor_add_one _
      field_simp at h ⊢
      linarith only [h]
    _ ≤ ∑ h ∈ V, tent r (h/s) := by
      apply sum_le_sum
      intro h hh
      apply le_max_of_le_right
      rw [abs_div,abs_of_pos hs]
      have hp : |(h:ℝ)|/s/r ≤ 1/2 := by
        rw [div_le_iff₀ hr,div_le_iff₀ hs]
        linarith only [(bound h hh).1]
      linarith only [hp]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg ha fun _ _ _ => (tent_range hr _).1

end Smoothing
end FourTerm
