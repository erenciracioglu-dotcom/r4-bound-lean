module

public import FourTermBound.DVCellApart

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DN
variable {p d C : ℕ} {w t c δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

variable {n a l m : ℕ} {b : ℝ}

open DT

variable {A : Chart p w U}

open MeasureTheory CX
variable {q : ℕ}

open DS


open LiftLaw
namespace Segment
variable (J : Segment A b) (R : Drawn A) (h : RealSize p A.a)

open Parts DQ

/-- The real arguments, modular labels and actual labels of one
evaluation of the DS product. No relation between the real and
modular long coordinates is needed in the forecast. -/
structure Mark (A : Chart p w U) where
  s : Vec I.n
  e : Vec 32
  t : Vec (rest p A.a)
  r : Pt A.longs
  u : Pt A.small.n
  v : Pt A.large.n

namespace Mark
variable (z z' : Mark A)

def inside (J : Segment A b) := J.contains z.u z.v z.r z.s z.e z.t
def time := joined (A:=A) z.s z.e z.t

def atSample (A : Chart p w U) (y : Pt A.total) : Mark A where
  s i := (y (A.first i):ℝ)/T p
  e i := (y (A.extra i):ℝ)/T p
  t i := (y (A.paired i):ℝ)/T p
  r i := y (Fin.castAdd A.actual i)
  u i := y (Fin.natAdd A.longs (Fin.natAdd A.large.n i))
  v i := y (Fin.natAdd A.longs (Fin.castAdd A.small.n i))

lemma in_band {y : Pt A.total} (hy : y ∈ J.V.support)
    (F : Fin n → Fin A.total) (hF : ∀ i, A.sides (F i) = T p) :
    (fun i => (y (F i):ℝ)/T p) ∈ (Band.atSlice J.fits F hF J.small).region := by
  rw [band_cells]
  intro i
  rw [div_mul_cancel₀ _ (time_pos p).ne']
  exact on_cell ((J.V.mem_support y).mp hy _)

lemma on_axis (V : Progressions n) {i : Fin n} {k : ℤ} (hk : k ∈ V.axis i) :
    (V.step:ℤ) ∣ k - V.base i := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp hk
  exact ⟨j,by ring⟩

lemma sample_inside {y : Pt A.total} (hy : y ∈ J.V.support) :
    (atSample A y).inside J := by
  have ht := (J.V.mem_support y).mp hy
  exact ⟨⟨(J.smallPart.mem_support _).mpr (fun i => ht _),
    (J.large.mem_support _).mpr (fun i => ht _),
    fun i => on_axis J.V (ht (Fin.castAdd A.actual i))⟩,
    in_band J hy A.first A.first_side,in_band J hy A.extra A.extra_side,
    in_band J hy A.paired A.paired_side⟩

end Mark

end Segment
end DN
end FourTerm
