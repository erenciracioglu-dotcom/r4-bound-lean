module

public import FourTermBound.DVLatticePair
public import FourTermBound.DVChartCode

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DL
namespace Lattice
open Module
variable {d n : ℕ} {P : Endo d} {x : V d} {h : Pt d}

open FiberSum.Cover

lemma read_real (r h : Pt d) : (readRow r h:ℝ) = rowValue r (point h) := by
  simp only [readRow,rowValue,point,Int.cast_sum,Int.cast_mul]

namespace System
variable (D : System P n)

lemma read (h : Pt d) (i) : (readRow (D.row i) h:ℝ) = D.L i (point h) := by
  rw [read_real,row_at]

lemma read_lift (h : Pt d) :
    lift (fun i => readRow (D.row i) h) = fun i => D.L i (point h) :=
  funext (D.read h)

variable {r : ℕ} {W : Kernel d}
  (F : System (perp W) n) (G : System F.core r) {v : ℝ}


def axes (hv : 0 < v) : RealAxes W (Fin r) where
  embed := G.embed v
  inside := F.real_mem G v
  coords := F.realCoords G v
  left := F.left G hv
  right _ := F.right G hv

def matrix (H : System P n) (v : ℝ) := Matrix.diagonal (H.factor v)

lemma det (hv : 0 < v) : (G.matrix v).det ≠ 0 := by
  rw [matrix,Matrix.det_diagonal]
  exact prod_ne_zero_iff.mpr fun i _ => (G.factor_pos hv i).ne'

theorem read_onto (z : Pt n) (b : Pt r) : ∃ h : Pt d,
    (∀ i, readRow (F.row i) h = z i) ∧ (∀ i, -readRow (G.row i) h = b i) := by
  obtain ⟨h,hz,hb⟩ := F.units_onto G z (-b)
  refine ⟨h,fun i => ?_,fun i => ?_⟩
  · exact Int.cast_injective (α:=ℝ) ((F.read h i).trans (hz i))
  apply Int.cast_injective (α:=ℝ)
  rw [Int.cast_neg,G.read,hb,Pi.neg_apply,Int.cast_neg,neg_neg]

def code (hv : 0 < v) : Code (F.axes G hv) (G.matrix v) (Fin n) where
  deck := G.row
  sheet := F.row
  drift := F.drift G v
  extra := F.extra
  onto := F.read_onto G
  along h := by
    rw [G.read_lift,F.read_lift,matrix,funext (Matrix.mulVec_diagonal _ _)]
    exact F.along G v (point h)
  across h := by
    rw [F.read_lift]
    exact F.across G hv (point h)

end System
end Lattice
end DL
end FourTerm
