module

public import FourTermBound.DVDFClassBound
public import FourTermBound.DVSimpleInputs
public import FourTermBound.DVDGWindow
public import FourTermBound.DVPairProportion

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

open DG
variable {S : Progressions J.n} {A : Axes J.n} {U₀ : Fin I.n → ℕ}


def projected (S : Progressions m) (A : Axes m) := S.axis A.i ×ˢ S.axis A.j

lemma get_in {S : Progressions m} (A : Axes m) (hz : z ∈ S.support) :
    A.get z ∈ projected S A :=
  A.pull (p:=S.axis) hz

lemma projected_pos (S : Progressions m) (A : Axes m) : (projected S A).Nonempty := by
  obtain ⟨x,hx⟩ := S.present
  exact ⟨_,get_in A hx⟩

lemma projected_avg (S : Progressions m) (A : Axes m) (F : Pair → ℝ) :
    avg S.support (fun z => F (A.get z)) = avg (projected S A) F := by
  rw [avg_resample (u':=S.support) (projected_pos S A) A.put A.get
    (fun _ hx _ hz => A.preserves (p:=S.axis) hx hz) (fun _ hz => get_in A hz) A.back A.read]
  simp only [A.read,avg.const S.present]

lemma projected_count (h : Settings I J N U₀ S b) (hb : 100 ≤ b) (A : Axes J.n) :
    (N:ℝ)^2 ≤ exp ((100*b)/4)*(projected S A).card := by
  have he (i : Fin J.n) : (N:ℝ) ≤ exp b*S.len i := by
    have ht := mul_le_mul_of_nonneg_left (h.length i) (exp_pos b).le
    rwa [mul_comm (N:ℝ),← mul_assoc,← exp_add,add_neg_cancel,exp_zero,one_mul] at ht
  rw [sq,projected,card_product,S.axis_count,S.axis_count,Nat.cast_mul]
  apply (mul_le_mul (he A.i) (he A.j) (Nat.cast_nonneg _) (by positivity)).trans
  rw [mul_mul_mul_comm,← exp_add]
  exact mul_le_mul_of_nonneg_right (exp_monotone (by linarith only [hb])) (by positivity)

lemma projected_diff (h : Settings I J N U₀ S b) (A : Axes J.n) :
    ∀ i ∈ projected S A, ∀ j ∈ projected S A, i-j ∈ DG.square N := by
  have hs : DI.Slice b J S := ⟨h.fits,h.step,fun j =>
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h.sides j)) (exp_pos _).le).trans (h.length j)⟩
  have ha (k : Fin J.n) (x : ℤ) (hx : x ∈ S.axis k) (y : ℤ) (hy : y ∈ S.axis k) :
      x-y ∈ band N := by
    have ht := mem_Ico.mp (hs.at_axis k hx)
    have hu := mem_Ico.mp (hs.at_axis k hy)
    have hh := h.sides k
    rw [in_band,abs_le]
    omega
  intro i hi j hj
  exact mem_product.mpr ⟨ha _ _ (mem_product.mp hi).1 _ (mem_product.mp hj).1,
    ha _ _ (mem_product.mp hi).2 _ (mem_product.mp hj).2⟩

end DF.Paths
end FourTerm
