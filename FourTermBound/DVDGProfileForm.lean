module

public import FourTermBound.DVDGShiftProbe
public import FourTermBound.DVDGSlopes

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing DD DH
open scoped ComplexConjugate
namespace DG.Profile
variable {n d k : ℕ} {b L r : ℝ} {G : Law d 1} {F : Test d k} {T : Vec d → ℂ}
  {a x y : Vec d} {u : Pt k} {g : Orbit n d k}

open DH.ScalarPartner

lemma profile_form (ht : DJ.Mode F b u T) (g : Orbit n d k) (x i j : Pt n)
    (v w : Pair → Pt n) :
    ∃ (a : Vec d) (X Y : Pair → Vec d) (p q : Pair → ℝ), Bounded a 1 ∧ ∀ z y,
      DJ.modeValue g u T (x+v z+w y+i) * conj (DJ.modeValue g u T (x+v z+w y+j)) =
        kernel (projectedLaw F.G u) T a (X z + Y y) * wave (p z + q y) := by
  obtain ⟨a,t,ha,he⟩ := formula ht g i j
  let X := fun z => g.X (x+v z+j)
  let Y := fun y => g.X (w y)-g.X 0
  let Z := Split.center g u
  let S := skew (projectedLaw F.G u)
  let p := fun z => Z (x+v z+i) - Z (x+v z+j) - S (X z+a) (asReal t) - S a (X z)
  let q := fun y => (Z (w y+i) - Z (w y+j) - (Z i-Z j)) - S (Y y) (asReal t) - S a (Y y)
  have hx (z y) : g.X (x+v z+w y+j) = X z + Y y := by
    rw [add_right_comm (x+v z) (w y) j,horizontal_add g (x+v z+j)]
  refine ⟨a,X,Y,p,q,ha,fun z y => ?_⟩
  rw [he,hx,center_split (Split.polynomial g u),add_right_comm (X z) (Y y) a]
  unfold p q Z S
  simp only [map_add,LinearMap.add_apply]
  congr 2
  ring

end DG.Profile
end FourTerm
