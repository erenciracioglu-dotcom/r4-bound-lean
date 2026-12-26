module

public import FourTermBound.DVSeriesWidths
public import FourTermBound.DVSeriesEvent

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Cubes
namespace Series
open DM Cubes.Count
variable {j n l m q L : ℕ} {a b h t N S R : ℝ}
variable {ν : Pos j → ℝ} {s t' : Finset (Col j)} {f g : Col j → ℂ}
variable {A D : ℝ} {M : ℕ}

variable {B : Block j l} {r : Test j l} {x : Pos j → ℤ}

def input (V : Progressions n) (j : ℕ) (o : Fin n) (x y : Fin l → Fin n) : Block j l :=
  ⟨choices j (V.axis o),fun i => choices j (V.axis (x i)),fun i => choices j (V.axis (y i))⟩

variable {I : Box} {V : Progressions I.n}

/-- The three families of columns, sampled independently as one
linear column and l pairs. Embedding the block into a larger table
requires the corresponding axes to be disjoint. -/
theorem usable (hv : DI.Slice b I V) (hj : j ≤ 3) (ht : 100 ≤ t) (hb : t ≤ b) (ha : b ≤ a)
    (hN : exp (5*t) ≤ N) (hl : 40000 ≤ l) (hl' : (l:ℝ) ≤ exp t)
    {o : Fin I.n} {x y : Fin l → Fin I.n} (ho : (I.H o:ℝ) ≤ N^2)
    (hx : ∀ i, I.H (x i) = ⌊exp (-t)*N⌋₊) (hy : ∀ i, I.H (y i) = ⌊exp (-t)*N⌋₊) :
    Valid (input V j o x y) ⌊exp (-t)*N⌋₊ (N^2) a := by
  obtain ⟨hs,hL,ht'⟩ := sizes ht (hb.trans ha) hN hl' rfl
  exact ⟨hj,hl,ht.trans (hb.trans ha),hs,hL,ht',choices_present _ _ _,base_bound hv o ho,
    fun i => wide hv hj (ht.trans hb) ha _ (hx i),
    fun i => wide hv hj (ht.trans hb) ha _ (hy i)⟩

/-- DOcount §3. The frequency is the fraction of the full set of
draws satisfying both conditions, including any empty assignment. -/
theorem event (p : Valid B L S a) (m : Tag j l q) (hr : a^4 ≤ R) :
    Estimate j (period S a) S a R (fun z =>
      (S:ℂ)^Fintype.card (Pos j) *
        (Cubes.freq B.all (fun u => poly u = z ∧ tag q u = m):ℂ))
      (transform B.all (mask m).weight poly (period S a)) := by
  simp_rw [← atom_eq]
  exact p.estimate (mask m) hr

end Series
end Cubes

end FourTerm
