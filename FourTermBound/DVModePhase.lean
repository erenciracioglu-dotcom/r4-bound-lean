module

public import FourTermBound.DVProductModes
public import FourTermBound.DVQuadraticSampling

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing
namespace DD
variable {d k m n f q D N : ℕ} {b r L B : ℝ} {I J : Box} {u : Pt k}
  {x y : Vec d} {G : Law d 1} {T : Vec d → ℂ}

open DH DH.Block
namespace Split
variable (G : Law d 1) (W : Law f 1)

open ScalarPartner
variable {F : Test d k} {H : Test f 1} {v : Pt 1} {V : Vec f → ℂ}

open DI.Sample
variable (g : Orbit m d k) (h : Orbit n f 1) (P : DI.Sample.Path n m)

def center (g : Orbit m d k) (u : Pt k) (y : Pt m) := rowValue u (g.Z y)

lemma polynomial (u : Pt k) : Quadratic (center g u) :=
  Quadratic.sum univ _ fun i => (g.quad i).mul_left _

lemma center_high (u : Pt k) (y : Pt m) :
    high (center g u) y = rowValue u (principal g y).2 := by
  simp only [center,principal,high,rowValue,← sum_add_distrib,sum_div,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  ring

def phase (u : Pt k) (v : Pt 1) (y : Pt m) :=
  center g u y + center (pull h P) v y

lemma phase_poly (u : Pt k) (v : Pt 1) : Quadratic (phase g h P u v) :=
  (polynomial g u).add (polynomial _ v)

lemma phase_high (u : Pt k) (v : Pt 1) (y : Pt m) :
    high (phase g h P u v) y = rowValue u (principal g y).2 +
      rowValue v (principal h (motion P.1 y)).2 := by
  unfold phase
  rw [high.add,center_high,center_high,principal.pull]

def slope := Stacked.stack (direction g) ((direction h).comp (motion P.1))
def offset : Vec (d+f) := Fin.append (g.X 0) ((pull h P).X 0)

lemma trace (y : Pt m) :
    pair (slope g h P y + offset g h P) = (g.X y,h.X (site P y)) := by
  have hi : direction h (motion P.1 y) = (pull h P).X y - (pull h P).X 0 :=
    congrArg Prod.fst (principal.pull h P y).symm
  have he : pair (slope g h P y) = (direction g y,direction h (motion P.1 y)) :=
    recover _ _
  change pair (slope g h P y) + pair (offset g h P) = _
  rw [he,offset,recover,hi]
  change (g.X y-g.X 0+g.X 0,(pull h P).X y - (pull h P).X 0 + (pull h P).X 0) = _
  rw [sub_add_cancel,sub_add_cancel]
  rfl

def law (F : Test d k) (u : Pt k) (H : Test f 1) (v : Pt 1) :=
  direct (projectedLaw F.G u) (projectedLaw H.G v)

theorem exact (ht : DJ.Mode F b u T) (hv : DJ.Mode H L v V) (y : Pt m) :
    reading (cut (product T V)) (law F u H v) (slope g h P y + offset g h P)
      (phase g h P u v y) =
    DJ.modeValue h v V (site P y) * DJ.modeValue g u T y := by
  rw [law,(cov_product _ _ (cov ht) (cov hv)).exact_sum,product,trace,phase,wave.add]
  simp only [center,pull,Function.comp_apply,DJ.modeValue]
  ring

end Split

end DD
end FourTerm
