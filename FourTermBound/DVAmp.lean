module

public import FourTermBound.DVAxisMove

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Pack
open Grid
open scoped ComplexConjugate
variable {n : ℕ} {I : Box} {r : ℝ}

lemma residual_le (x : ℝ) (z : ℤ) : |residual x| ≤ |x-z| := by
  by_cases h : |x-z| < 1/2
  · rw [residual,nearest_eq h]
  apply le_trans _ (le_of_not_gt h)
  rw [residual,nearest,abs_le]
  constructor <;> linarith only [Int.floor_le (x+1/2),Int.lt_floor_add_one (x+1/2)]

lemma residual_sub (x y : ℝ) : |residual (x-y)| ≤ |residual x|+|residual y| := by
  apply (residual_le _ (nearest x-nearest y)).trans
  rw [Int.cast_sub,show x-y-((nearest x:ℝ)-nearest y) = residual x - residual y by
    unfold residual; ring]
  exact abs_sub _ _

lemma amp_sub {H : ℝ} (hh : 0 ≤ H) (x y : ℝ) :
    amp H (x-y) ≤ 2*amp H x*amp H y := by
  have hx := one H x
  have hy := one H y
  have he : amp H x ≤ amp H x*amp H y := le_mul_of_one_le_right (pos _ _).le hy
  have he' : amp H y ≤ amp H x*amp H y := le_mul_of_one_le_left (pos _ _).le hx
  apply max_le
  · linarith only [he,hx]
  · linarith only [he,he',dist H x,dist H y,mul_le_mul_of_nonneg_left (residual_sub x y) hh]

lemma prod_one {α : Type} (s : Finset α) (f : α → ℝ) (h : ∀ i, 1 ≤ f i) :
    1 ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi]
    exact one_le_mul_of_one_le_of_one_le (h i) ih

lemma prod_sub {α β : Type} [Fintype α] [Fintype β] (f : α → ℝ) (h : ∀ i, 1 ≤ f i)
    (g : β → α) (hg : Function.Injective g) : (∏ j, f (g j)) ≤ ∏ i, f i := by
  let s := univ.image g
  rw [← prod_image hg.injOn,← prod_sdiff (subset_univ s),mul_comm]
  exact le_mul_of_one_le_right (zero_le_one.trans (prod_one s f h)) (prod_one _ f h)

lemma amp_coord (I : Box) (v : Vec I.n) (i : Fin I.n) : amp (I.H i) (v i) ≤ load I v := by
  let f := fun j => amp (I.H j) (v j)
  have hh := prod_sub f (fun _ => one _ _) (fun _ : Unit => i) (fun _ _ _ => Subsingleton.elim _ _)
  simpa only [prod_const,card_univ,Fintype.card_unit,pow_one] using! hh

lemma load_sub (I : Box) (x y : Vec I.n) :
    load I (x-y) ≤ 2^I.n * load I x * load I y := by
  unfold load
  apply le_trans (Smoothing.prod_mono univ _ _ (fun _ => (pos _ _).le)
    (fun i => amp_sub (Nat.cast_nonneg (I.H i)) (x i) (y i)))
  simp only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,le_refl]

lemma load_y {a l : ℕ} (R : Blocks n a l) (U : Progressions n)
    (v : Vec n) (i : Fin a) : (∏ j, amp (U.len (R.y i j)) (v (R.y i j))) ≤ load U.box v :=
  prod_sub (fun t => amp (U.len t) (v t)) (fun _ => one _ _) (R.y i) (fun _ _ h =>
    ((R.y_inj _ _ _ _).mp h).2)

end Pack
end FourTerm
