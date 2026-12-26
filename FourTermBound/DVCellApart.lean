module

public import FourTermBound.DVCellInside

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

variable {u : Pt A.small.n} {v : Pt A.large.n} {r : Pt A.longs}

lemma long_scale (hT : exp b * (M:ℝ)^4 ≤ T p) (i : Fin A.longs) :
    M^4 ≤ J.V.len (Fin.castAdd A.actual i) := by
  apply Plan.scale (b:=Real.log (T p)) J.fits
  · rwa [exp_log (time_pos p)]
  change exp _ ≤ (A.sides (Fin.castAdd A.actual i):ℝ)
  rw [A.sides_long,exp_log (time_pos p)]

include hw in
lemma cells_of (hh : W.contains u v r s e t') :
    (∀ i : Fin A.longs, Cell (D.piece x) (Fin.castAdd A.actual i)
      (joined (A:=A) s e t' i*T p) ∧ ((D.piece x).step:ℤ) ∣ r i -
        (D.piece x).base (Fin.castAdd A.actual i)) ∧
    (∀ i, v i ∈ (D.piece x).axis (Fin.natAdd A.longs (Fin.castAdd A.small.n i))) ∧
    (∀ i, u i ∈ (D.piece x).axis (Fin.natAdd A.longs (Fin.natAdd A.large.n i))) := by
  rw [← hw]
  exact ⟨fun i => ⟨W.in_cells.mp hh.2 i,hh.1.2.2 i⟩,
    (W.large.mem_support v).mp hh.1.2.1,(W.smallPart.mem_support u).mp hh.1.1⟩

lemma eq_parts {l a m : ℕ} (x y : Fin (l+(a+m)) → ℕ)
    (hl : ∀ i, x (Fin.castAdd (a+m) i) = y (Fin.castAdd (a+m) i))
    (ha : ∀ i, x (Fin.natAdd l (Fin.castAdd m i)) = y (Fin.natAdd l (Fin.castAdd m i)))
    (hm : ∀ i, x (Fin.natAdd l (Fin.natAdd a i)) = y (Fin.natAdd l (Fin.natAdd a i))) :
    x = y :=
  funext (Fin.addCases hl (Fin.addCases ha hm))

include hw hx hT in
lemma apart_pieces (Y : Segment A b') (hw' : Y.V = D.piece y) (hy : y ∈ D.starts)
    (hh : W.contains u v r s e t') (hh' : Y.contains u v r s e t') : x = y := by
  obtain ⟨hx₁,hx₂,hx₃⟩ := J.cells_of W D hw hh
  obtain ⟨hy₁,hy₂,hy₃⟩ := J.cells_of Y D hw' hh'
  apply eq_parts (l:=A.longs) (a:=A.large.n) (m:=A.small.n)
  · exact fun i => D.separate_cells hx hy (J.long_scale hT i) (hx₁ i).2 (hy₁ i).2
      (hx₁ i).1 (hy₁ i).1
  · exact fun i => D.apart_axis hx hy (hx₂ i) (hy₂ i)
  exact fun i => D.apart_axis hx hy (hx₃ i) (hy₃ i)

end Segment
end DN
end FourTerm
