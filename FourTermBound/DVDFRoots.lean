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


def roots (L : Finset (Pt n)) (T : Finset (Pt m)) (V : Slopes n m) :=
  L ∪ T.biUnion (fun y => L.image (fun x => x - motion V y))

lemma cover (L : Finset (Pt n)) (V : Slopes n m) (hz : z ∈ T) :
    L ⊆ (roots L T V).image (fun x => x+motion V z) := by
  intro x hx
  refine mem_image.mpr ⟨x-motion V z,mem_union_right _ ?_,sub_add_cancel _ _⟩
  exact mem_biUnion.mpr ⟨z,hz,mem_image_of_mem _ hx⟩

lemma Off.reindex (h : Off L f) (V : Slopes n m) (hz : z ∈ T) (w : Pt m) :
    (∑ x ∈ roots L T V, f (x+motion V z)*f (x+motion V w)) =
      ∑ x ∈ L, f x*f (x+motion V (w-z)) := by
  have hh : Off L (fun x => f x*f (x+motion V (w-z))) :=
    fun x hx => by simp [h x hx]
  have hi : Function.Injective (fun x => x+motion V z) := fun _ _ => add_right_cancel
  rw [← hh.sum (cover L V hz),sum_image hi.injOn]
  apply sum_congr rfl
  intro x _
  rw [map_sub,add_assoc,add_sub_cancel]

lemma square_expand {α : Type} (s : Finset α) (F : α → ℝ) :
    (avg s F)^2 = avg s (fun z => avg s (fun w => F z*F w)) := by
  simp only [avg.mul,avg.mul_right,sq]

lemma Off.square (h : Off L f) (T : Finset (Pt m)) (V : Slopes n m) :
    avg L (fun x => (avg T fun z => f (x+motion V z))^2) ≤
      avg T (fun z => avg T (fun w => cov L f (motion V (w-z)))) := by
  have hl : L ⊆ roots L T V := subset_union_left
  unfold avg
  apply le_trans (div_le_div_of_nonneg_right
    (sum_le_sum_of_subset_of_nonneg hl (fun _ _ _ => sq_nonneg _)) (Nat.cast_nonneg _))
  change (∑ x ∈ roots L T V, (avg T fun z => f (x+motion V z))^2) / (L.card:ℝ) ≤
    avg T (fun z => avg T (fun w => cov L f (motion V (w-z))))
  simp_rw [square_expand,avg.commute_sum,div_eq_mul_inv]
  rw [← avg.mul_right]
  apply avg.mono
  intro z hz
  rw [← avg.mul_right]
  apply avg.mono
  intro w _
  rw [h.reindex V hz w,cov,avg,div_eq_mul_inv]

def sampled (f : Pt n → ℝ) (T : Finset (Pt m)) (P : DI.Sample.Path n m) :=
  avg T fun z => f (site P z)

lemma second {f : Pt I.n → ℝ} (h : Off I.sites f) (U : Fin I.n → ℕ) (T : Finset (Pt m)) :
    (rule I m U).apply (fun P => (sampled f T P)^2) ≤
      avg T (fun z => avg T (fun w => pairing I.sites f (choices m U) (w-z))) := by
  rw [path_avg]
  apply le_trans (avg.mono (fun V _ => h.square T V))
  rw [avg.commute]
  exact (avg.congr (fun _ _ => avg.commute _ _ _)).le

end DF.Paths
end FourTerm
