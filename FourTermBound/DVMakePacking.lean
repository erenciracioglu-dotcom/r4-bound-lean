module

public import FourTermBound.DVCellApart
public import FourTermBound.DVSiteList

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

variable (Z : Window A) (D : Plan Z.V q M) (call : Call p C δ w t I f U)
  (hb : B p ≤ b) (hm : exp b ≤ (modulusLimit (budget p w):ℝ))
  (hc : exp (B p) * (M:ℝ)^4 ≤ exp b) {x y : Fin A.total → ℕ}

def pieceAt (x : Fin A.total → ℕ) : Segment A b :=
  if hx : x ∈ D.starts then
    from_slice (A:=A) (V:=D.piece x) call hb hm (Plan.fits (I:=A.box) (V:=Z.V) D hx Z.fits hc)
  else
    raiseTo Z hb

lemma known_piece (hx : x ∈ D.starts) :
    (pieceAt Z D call hb hm hc x).V = D.piece x := by
  rw [pieceAt,dite_eq_left hx]; rfl

include call hm hc in
lemma enough_time : exp (B p) * (M:ℝ)^4 ≤ T p :=
  (hc.trans hm).trans
    (Nat.cast_le.mpr ((Nat.le_self_pow (by decide : (8:ℕ) ≠ 0) _).trans call.late.upper))

theorem make_packing :
    (source Z).Packing D.starts (pieceAt Z D call hb hm hc) := by
  have ht := enough_time call hm hc
  have hw := fun x hx => known_piece Z D call hb hm hc (x:=x) hx
  refine ⟨?_,?_,?_,?_⟩
  · intro x hx
    rw [hw x hx]
    exact D.inside hx
  · exact fun x hx => (source Z).cell_interior _ D (hw x hx) hx ht
  · exact fun x hx _ _ _ => (source Z).still_sees _ D (hw x hx) hx
  exact fun _ _ _ _ _ _ x hx y hy =>
    (source Z).apart_pieces _ D (hw x hx) hx ht _ (hw y hy) hy

lemma pieces_count :
    (∑ i ∈ D.starts, ((pieceAt Z D call hb hm hc i).V.support.card:ℝ)) ≤
      Z.V.support.card := by
  apply le_trans _ D.total
  exact sum_le_sum fun i hi => by rw [known_piece Z D call hb hm hc hi]

end Segment
end DN
end FourTerm
