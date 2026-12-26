module

public import FourTermBound.DVCellBand
public import FourTermBound.DVCellResidue
public import FourTermBound.DVPieceFits
public import FourTermBound.DVPackedMean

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

variable {M : ℕ} {s : Vec I.n} {e : Vec 32} {t' : Vec (rest p A.a)}

variable {b' : ℝ} (W : Segment A b') (D : Plan J.V q M)
  {x y : Fin A.total → ℕ}
  (hw : W.V = D.piece x) (hx : x ∈ D.starts)
  (hT : exp b * (M:ℝ)^4 ≤ T p)

include hw hx hT in
lemma region_in (F : Fin n → Fin A.total) (hF : ∀ i, A.sides (F i) = T p) :
    (Band.atSlice W.fits F hF W.small).region ⊆
    (Band.atSlice J.fits F hF J.small).region := by
  intro z hz
  rw [band_cells] at hz ⊢
  rw [hw] at hz
  intro i
  apply D.cell_inside hx _ (hz i)
  apply Plan.scale (b:=Real.log (T p)) J.fits
  · rwa [exp_log (time_pos p)]
  change exp _ ≤ (A.sides (F i):ℝ)
  rw [hF,exp_log (time_pos p)]

include hw hx hT in
lemma cell_interior : Interior J W :=
  ⟨J.region_in W D hw hx hT A.first A.first_side,
   J.region_in W D hw hx hT A.extra A.extra_side,
   J.region_in W D hw hx hT A.paired A.paired_side⟩

include hw hx in
lemma still_sees {u : Pt A.small.n} {v : Pt A.large.n} {r : Pt A.longs}
    (hz : W.sees u v r) : J.sees u v r := by
  have he : W.V.support ⊆ J.V.support := by rw [hw]; exact D.inside hx
  obtain ⟨hl,hr⟩ := W.in_parent J he
  refine ⟨hl hz.1,hr hz.2.1,?_⟩
  intro i
  have ht := hz.2.2 i
  change (W.V.step:ℤ) ∣ r i - W.V.base (Fin.castAdd A.actual i) at ht
  rw [hw] at ht
  exact D.old_mod ht

end Segment
end DN
end FourTerm
