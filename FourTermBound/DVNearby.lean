module

public import FourTermBound.DVInputMark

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


namespace Mark
variable {M : ℕ} {z z' : Mark A}

def closeAt (q M h : ℕ) (x y : ℤ) :=
  (q:ℤ) ∣ x-y ∧ |(x:ℝ)-y| ≤ 2*h/(M:ℝ) ∧ (h < M → x = y)

def Near (q M : ℕ) (z z' : Mark A) :=
  (Matches q z.r z'.r ∧ ∀ i, |z.time i-z'.time i| ≤ 2/(M:ℝ)) ∧
  (∀ i, closeAt q M (side (B p) A.large.R A.large.N i) (z.v i) (z'.v i)) ∧
  (∀ i, closeAt q M (side (B p) A.small.R A.small.N i) (z.u i) (z'.u i))

variable {b' : ℝ} (W : Segment A b') (D : Plan J.V q M) {x : Fin A.total → ℕ}
  (hw : W.V = D.piece x) (hT : exp b * (M:ℝ)^4 ≤ T p)

include hw hT in
theorem nearby (hz : z.inside W) (hz' : z'.inside W) : Near q M z z' := by
  obtain ⟨h₁,h₂,h₃⟩ := J.cells_of W D hw hz
  obtain ⟨g₁,g₂,g₃⟩ := J.cells_of W D hw hz'
  refine ⟨⟨fun i => D.keep_mod (h₁ i).2 (g₁ i).2,?_⟩,?_,?_⟩
  · intro i
    have hl := Plan.long_width (I:=A.box) (V:=J.V) D (x:=x) J.fits (J.long_scale hT i)
    change _ ≤ 2*(A.sides (Fin.castAdd A.actual i):ℝ)/(M:ℝ) at hl
    rw [A.sides_long] at hl
    have ht : |z.time i*T p-z'.time i*T p| ≤ 2*(T p:ℝ)/(M:ℝ) :=
      (cell_size (h₁ i).1 (g₁ i).1).trans hl
    rw [← sub_mul,abs_mul,abs_of_pos (time_pos p),mul_div_right_comm] at ht
    exact le_of_mul_le_mul_right ht (time_pos p)
  · intro i
    rw [← A.sides_large i]
    exact Plan.distance (I:=A.box) (V:=J.V) D J.fits (h₂ i) (g₂ i)
  intro i
  rw [← A.sides_small i]
  exact Plan.distance (I:=A.box) (V:=J.V) D J.fits (h₃ i) (g₃ i)

lemma included {W : Segment A b'} (hd : Interior J W)
    (hl : ∀ u v r, W.sees u v r → J.sees u v r)
    (hz : z.inside W) : z.inside J :=
  ⟨hl _ _ _ hz.1,hd.piv hz.2.1,hd.extra hz.2.2.1,hd.last hz.2.2.2⟩

end Mark

end Segment
end DN
end FourTerm
