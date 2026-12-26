module

public import FourTermBound.DVMonomialLift
public import FourTermBound.DVPackColumns

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Cubes.Count
open Matrix DM DM.Cube Grid
variable {d n j : ℕ} {W : Kernel d}

open FiberSum.Cover
variable {X : Table n j}

variable {l a : ℕ} {e : Fin l → Fin n}

lemma root_linear (X : Table n j) (k : Fin n) :
    (quadratics X).col (mon none (some k)) = Series.linear (X k) := by
  rw [← column_extract,← Series.extract_result (Series.linear (X k))]
  apply congrArg Series.extract
  funext s
  rw [at_mon,hom_none,one_mul,hom_some,face_eq]
  exact (Series.linear_read _ _).symm

lemma both_linear (X : Table n j) (k t : Fin n) :
    (quadratics X).col (mon (some k) (some t)) = productCol (X k) (X t) := by
  rw [← column_extract,← Series.extract_result (productCol (X k) (X t))]
  apply congrArg Series.extract
  funext s
  rw [at_mon,hom_some,hom_some,face_eq,face_eq]
  exact (Series.product_read _ _ _).symm

def specified (G : Blocks n a l) (i : Fin a) : Mono n → ℤ :=
  unitAt (mon none (some (G.r i))) +
    ∑ k, unitAt (mon (some (G.x i k)) (some (G.y i k)))

lemma specified_image (G : Blocks n a l) (i : Fin a) (X : Table n j) :
    (quadratics X).mulVec (specified G i) = Series.poly (Series.pack G X i) := by
  change (quadratics X).mulVecLin (specified G i) = _
  rw [specified,map_add,map_sum]
  simp only [mulVecLin_apply,mul_one_col,root_linear,both_linear]
  rfl

lemma fixed_image (G : Blocks l a n) (i : Fin a) {m : ℕ} (e : Fin l → Fin m) (X : Table m j) :
    (quadratics X).mulVec (extendWord e (specified G i)) =
      Series.poly (Series.pack G (X ∘ e) i) := by
  rw [extend_image,specified_image]

end Cubes.Count
end FourTerm
