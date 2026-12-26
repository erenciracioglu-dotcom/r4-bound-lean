module

public import FourTermBound.DVAffineRoute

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


def Off (L : Finset (Pt n)) (f : Pt n → ℝ) := ∀ x, x ∉ L → f x = 0

def energy (L : Finset (Pt n)) (f : Pt n → ℝ) := avg L (fun x => (f x)^2)

def cov (L : Finset (Pt n)) (f : Pt n → ℝ) (y : Pt n) := avg L (fun x => f x*f (x+y))

def pairing (L : Finset (Pt n)) (f : Pt n → ℝ) (R : Finset (Slopes n m)) (z : Pt m) :=
  avg R (fun V => cov L f (motion V z))

lemma Off.sum (h : Off L f) {M : Finset (Pt n)} (hl : L ⊆ M) :
    ∑ x ∈ M, f x = ∑ x ∈ L, f x :=
  (sum_subset hl fun x _ hn => h x hn).symm

lemma Off.shift (h : Off L f) (y : Pt n) :
    avg L (fun x => (f (x+y))^2) ≤ energy L f := by
  have hi : Function.Injective (fun x => x+y) := fun _ _ => add_right_cancel
  have hh : Off L (fun x => (f x)^2) := fun x hx => by simp [h x hx]
  rw [avg,energy,avg]
  have hi' : (∑ x ∈ L.image (fun x => x+y), (f x)^2) = ∑ x ∈ L, (f (x+y))^2 :=
    sum_image hi.injOn
  rw [← hi']
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply le_trans _ (hh.sum (show L ⊆ (L.image fun x => x+y) ∪ L from subset_union_right)).le
  exact sum_le_sum_of_subset_of_nonneg subset_union_left fun _ _ _ => sq_nonneg _

lemma Off.covariance (h : Off L f) (y : Pt n) : cov L f y ≤ energy L f := by
  have ht : 2*cov L f y ≤ energy L f + avg L (fun x => (f (x+y))^2) := by
    rw [cov,energy,← avg.mul,← avg.add]
    exact avg.mono fun x _ => by linarith only [sq_nonneg (f x-f (x+y))]
  linarith only [ht,h.shift y]

lemma Off.pair_bound (h : Off L f) (hr : R.Nonempty) (z : Pt m) :
    pairing L f R z ≤ energy L f :=
  avg.bound hr fun _ _ => h.covariance _

end DF.Paths
end FourTerm
