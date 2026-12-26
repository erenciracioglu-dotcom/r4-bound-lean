module

public import FourTermBound.DVDGWindow

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DI.Sample
namespace DG
variable {n m p d N D k u l : ℕ} {I J : Box} {b R : ℝ}


variable {z w y : Pair} {s : Finset Pair}

variable {U : Fin I.n → ℕ} {i : Fin I.n} {x x' : Pt I.n}

namespace Axes
variable (A B : Axes m) (V : Progressions m)

def gather (V : Slopes n m) : Block n := fun i => A.get (V i)
def write (V : Slopes n m) (W : Block n) : Slopes n m := fun i => A.put (V i) (W i)

variable {U' : Fin n → ℕ}

lemma slopes_replace (U : Fin n → ℕ) (f : Slopes n m → ℝ) :
    avg (choices m U) f = avg (choices m U)
      (fun V => avg (columns U) (fun W => f (A.write V W))) := by
  apply avg_resample (column_pos U) A.write A.gather
  · intro V hv W hw
    exact Fintype.mem_piFinset.mpr fun i => A.preserves
      (p:=fun _ => band (U i)) (Fintype.mem_piFinset.mp hv i) (Fintype.mem_piFinset.mp hw i)
  · intro V hv
    exact Fintype.mem_piFinset.mpr fun i =>
      A.pull (p:=fun _ => band (U i)) (Fintype.mem_piFinset.mp hv i)
  · intro V W
    exact funext fun _ => A.back _ _
  intro V W
  exact funext fun _ => A.read _ _

lemma written (V : Slopes n m) (W : Block n) : A.gather (A.write V W) = W :=
  funext fun _ => A.read _ _

lemma untouched (h : A.Separate B) (V : Slopes n m) (W : Block n) :
    A.gather (B.write V W) = A.gather V := by
  ext i <;> simp [gather,write,get,put,h.1,h.2.1,h.2.2.1,h.2.2.2]

lemma read_blocks (h : A.Separate B) (U : Fin n → ℕ) (f : Block n → Block n → ℝ) :
    avg (choices m U) (fun V => f (A.gather V) (B.gather V)) =
      avg (columns U) (fun W => avg (columns U) (fun Z => f W Z)) := by
  rw [B.slopes_replace U,A.slopes_replace U]
  simp only [A.untouched B h,B.written,A.written,avg.const ⟨_,stopped m U⟩]

lemma mapped (V : Slopes n m) (z : Pair) (D : ℕ) :
    motion V ((D:ℤ) • A.inc z) = displacement D (A.gather V) z := by
  rw [map_zsmul]
  ext i
  simp [inc,gather,get,displacement,motion,value,add_mul,sum_add_distrib,ite_mul]

lemma point_split (x : Pt m) (z w : Pair) :
    V.point (A.base B x + A.inc z + B.inc w) =
    V.point (A.base B x) + (V.step:ℤ) • A.inc z + (V.step:ℤ) • B.inc w := by
  ext i
  simp only [Progressions.point,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add]
  ring

lemma site_split (I : Box) (P : DI.Sample.Path I.n m) (x : Pt m) (z w : Pair) :
    pad I (site P (V.point (A.base B x + A.inc z + B.inc w))) =
      pad I (site P (V.point (A.base B x))) +
      shift I V.step (A.gather P.1) z + shift I V.step (B.gather P.1) w := by
  rw [point_split,site,map_add (motion P.1),map_add (motion P.1),A.mapped,B.mapped]
  simp only [site,map_add,shift,add_assoc]

end Axes

end DG
end FourTerm
