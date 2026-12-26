module

public import FourTermBound.DVDFCovariance

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing DI.Sample
namespace DF.Paths
variable {I J : Box} {n m N D q : ℕ} {a b c u ε r : ℝ}
  {L : Finset (Pt n)} {f g : Pt n → ℝ} {x y : Pt n}
  {T : Finset (Pt m)} {z w : Pt m} {V W : Slopes n m}
  {R H : Finset (Slopes n m)} {U : Fin n → ℕ}


section
variable {α : Type} [AddCommGroup α] [DecidableEq α] {A B C : Finset α} {F G : α → ℝ}

omit [AddCommGroup α] in
lemma trim_sum (h : A ⊆ B) (hh : B ⊆ C) (F : α → ℝ) :
    |(∑ x ∈ C, F x) - ∑ x ∈ B, F x| ≤ ∑ x ∈ C \ A, |F x| := by
  rw [← sum_sdiff hh,add_sub_cancel_right]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum_of_subset_of_nonneg
    (sdiff_subset_sdiff (Subset.refl _) h) fun _ _ _ => abs_nonneg _)

lemma shifted_sum (h : A ⊆ C) (d : α) (hp : ∀ x ∈ A, x+d ∈ C)
    (hm : ∀ x ∈ A, x-d ∈ C) (he : ∀ x, F x = G (x+d)) :
    |(∑ x ∈ C, F x) - ∑ x ∈ C, G x| ≤ (∑ x ∈ C \ A, |F x|) + ∑ x ∈ C \ A, |G x| := by
  let X := C.filter (fun x => x+d ∈ C)
  let Y := X.image (fun x => x+d)
  have hX : A ⊆ X := fun x hx => mem_filter.mpr ⟨h hx,hp x hx⟩
  have hY : A ⊆ Y := by
    intro y hy
    exact mem_image.mpr ⟨y-d,mem_filter.mpr ⟨hm y hy,by simpa using h hy⟩,sub_add_cancel _ _⟩
  have hy : Y ⊆ C := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp hx).2
  have hi : Function.Injective (fun x => x+d) := fun _ _ => add_right_cancel
  have hw : ∑ x ∈ X, F x = ∑ x ∈ Y, G x := by
    unfold Y
    rw [sum_image hi.injOn]
    exact sum_congr rfl fun x _ => he x
  apply (abs_sub_le _ (∑ x ∈ X, F x) _).trans
  apply add_le_add (trim_sum hX (filter_subset _ _) F)
  rw [hw,abs_sub_comm]
  exact trim_sum hY hy G

end

def edge (R H : Finset (Slopes n m)) := ((R \ H).card:ℝ) / (R.card:ℝ)
def atSlope (R : Finset (Slopes n m)) (f : Pt n → ℝ) (z : Pt m) (x : Pt n) :=
  avg R (fun V => f (x+motion V z))

def Move (R H : Finset (Slopes n m)) (z : Pt m) (x y : Pt n) :=
  ∃ W : Slopes n m, motion W z = x-y ∧ (∀ V ∈ H, V+W ∈ R) ∧ (∀ V ∈ H, V-W ∈ R)

lemma add_motion (V W : Slopes n m) (z : Pt m) :
    motion (V+W) z = motion V z + motion W z := by
  ext
  simp [motion,mul_add,sum_add_distrib]

lemma Move.change (h : Move R H z x y) (hs : H ⊆ R) (f : Pt n → ℝ) :
    |atSlope R f z x - atSlope R f z y| ≤ edge R H *
      (atSlope (R \ H) (fun v => |f v|) z x + atSlope (R \ H) (fun v => |f v|) z y) := by
  obtain ⟨W,hw,hp,hm⟩ := h
  have he := shifted_sum (F:=fun V => f (x+motion V z)) (G:=fun V => f (y+motion V z))
    hs W hp hm (fun V => by rw [add_motion,hw]; congr 1; abel)
  unfold edge atSlope avg
  rw [← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) R.card)]
  apply (div_le_div_of_nonneg_right he (Nat.cast_nonneg _)).trans
  by_cases hh : (R \ H).card = 0
  · rw [card_eq_zero.mp hh]
    simp
  have hn : ((R \ H).card:ℝ) ≠ 0 := by exact_mod_cast hh
  rw [← add_div,div_mul_div_comm,mul_comm (R.card:ℝ),mul_div_mul_left _ _ hn]

end DF.Paths
end FourTerm
