module

public import FourTermBound.DVDGSwap
public import FourTermBound.DVUseDivision

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DI.Sample DN DN.Menu DN.Parts DQ
namespace DH
variable {I J : Box} {m n d k q M N D : ℕ} {b H r c : ℝ}
    {F : Test d k} {A : DI.Item} {P : DI.Sample.Path n m} {S : Progressions m}
    {U : Fin I.n → ℕ} {w : Pt n → ℝ}

variable {i : Fin I.n} {j : Fin m} {L B : ℝ}

def vary (i : Fin n) (j : Fin m) (P : DI.Sample.Path n m) (z : ℤ) :
    DI.Sample.Path n m := (Function.update P.1 i (Function.update (P.1 i) j z),P.2)

lemma vary_at (P : DI.Sample.Path n m) (i : Fin n) (j : Fin m) (z : ℤ) :
    (vary i j P z).1 i j = z := by simp [vary]

lemma vary_back (P : DI.Sample.Path n m) (i : Fin n) (j : Fin m) (z : ℤ) :
    vary i j (vary i j P z) (P.1 i j) = P := by
  simp [vary]

lemma vary_mem {P : DI.Sample.Path I.n m}
    (h : P ∈ DI.Sample.choices m U ×ˢ I.sites) {z : ℤ} (hz : z ∈ band (U i)) :
    vary i j P z ∈ DI.Sample.choices m U ×ˢ I.sites := by
  obtain ⟨hv,hx⟩ := mem_product.mp h
  refine mem_product.mpr ⟨directions.mpr fun l t => ?_,hx⟩
  by_cases e : l = i
  · subst l
    by_cases h' : t = j
    · simpa only [h',vary_at] using hz
    simpa [vary,h'] using directions.mp hv i t
  simpa [vary,e] using directions.mp hv l t

lemma column_at (V : Slopes n m) (j : Fin m) (l : Fin n) :
    motion V (axis j) l = V l j := by
  simp [motion,axis,Pi.single_apply]

lemma vary_column (P : DI.Sample.Path n m) (i : Fin n) (j : Fin m) (z : ℤ) :
    motion (vary i j P z).1 (axis j) =
      motion (vary i j P 0).1 (axis j) + z • axis i := by
  ext l
  simp only [Pi.add_apply,column_at]
  by_cases h : l = i
  · subst l
    simp [vary_at,axis]
  simp [vary,h,axis]

end DH
end FourTerm
