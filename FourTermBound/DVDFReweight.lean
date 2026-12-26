module

public import FourTermBound.DVDFWindowMean

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing DI.Sample
namespace DF.Translate
variable {I J : Box} {n m N D q : ℕ} {a b c u ε r L : ℝ}
  {E F : Pt n → ℝ} {x y : Pt n} {T : Progressions m} {z w : Pt m}
  {V W : Slopes n m} {C : Progressions n} {U : Fin I.n → ℕ}
  {S : Progressions J.n} {M : Finset ℕ} {f g : Pt I.n → ℝ}

open DF.Fourier
variable {B : Finset (Pt n)} {Λ : Finset (Pt n → ℂ)} {χ : Pt n → ℂ}

open scoped ComplexConjugate
variable {R : Progressions m}

variable {P : Mesh.Partition I b} {A : Slopes I.n J.n} {j t : Pt J.n}
  {ω : DI.Sample.Path I.n J.n → ℝ}


def reweight (I : Box) (ω : DI.Sample.Path I.n m → ℝ) (V : Slopes I.n m)
    (t : Pt m) (X : Pt I.n) :=
  if X-motion V t ∈ I.sites then ω (V,X-motion V t) else 0

lemma weight_bound (hw : ∀ z, 0 ≤ ω z ∧ ω z ≤ 1) (A : Slopes I.n J.n) (t : Pt J.n)
    (X : Pt I.n) : 0 ≤ reweight I ω A t X ∧ reweight I ω A t X ≤ 1 := by
  unfold reweight
  split
  · exact hw _
  exact ⟨le_rfl,zero_le_one⟩

lemma change_root {s : Finset (Pt n)} (hf : Paths.Off s F) (E : Pt n → ℝ) (y : Pt n) :
    avg s (fun x => E x * F (x+y)) =
      avg s (fun x => (if x-y ∈ s then E (x-y) else 0) * F x) := by
  have ht x : E x*F (x+y) = if x+y ∈ s then E x*F (x+y) else 0 := by
    by_cases h : x+y ∈ s
    · simp [h]
    simp [h,hf _ h]
  rw [avg,avg]
  congr 1
  conv_lhs => arg 2; ext x; rw [ht]
  simp only [ite_mul,zero_mul,← sum_filter]
  refine sum_bij' (fun x _ => x+y) (fun x _ => x-y) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).2,by simpa using (mem_filter.mp hx).1⟩
  · intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).2,by simpa using (mem_filter.mp hx).1⟩
  · exact fun _ _ => add_sub_cancel_right _ _
  · exact fun _ _ => sub_add_cancel _ _
  intro x _
  rw [add_sub_cancel_right]

lemma recenter (hf : Paths.Off I.sites f) (ω : DI.Sample.Path I.n J.n → ℝ)
    (A : Slopes I.n J.n) (t j : Pt J.n) :
    avg I.sites (fun x => ω (A,x)*f (site (A,x) (t+Dq S j))) =
      avg I.sites (fun x => reweight I ω A t (x-displacement S A j)*f x) := by
  apply (change_root hf (fun x => ω (A,x)) (motion A (t+Dq S j))).trans
  apply avg.congr
  intro x _
  simp only [reweight,displacement,map_add,add_comm (motion A t),← sub_sub]
  by_cases he : x - motion A (Dq S j) - motion A t ∈ I.sites <;> simp [he]

end DF.Translate
end FourTerm
