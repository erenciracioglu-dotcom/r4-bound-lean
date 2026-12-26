module

public import FourTermBound.DVDEDivide

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DE
variable {I : Box} {m n d k q D Q t : ℕ} {a b c u v r R L : ℝ}
  {V W : Progressions I.n} {x y : Vec I.n}

open DH Smoothing
variable {G : Law d 1} {E A K p e f M N : Vec d}

variable {X : Pt I.n → Vec d} {Z : Pt I.n → ℝ}

lemma integral_price (s : Pt d) : RationalAt (n:=n) 0 (fun _ => asReal s) := by
  refine ⟨1,by decide,by simp,fun _ => s,fun y => ?_,fun l x y _ i => ?_⟩
  · ext
    simp [DQ.frac,asReal]
  simp

lemma reduced_base (x : Vec d) : ∃ p : Pt d, Bounded (x-asReal p) 1 := by
  refine ⟨fun i => ⌊x i⌋,fun i => ?_⟩
  change |x i - ↑⌊x i⌋| ≤ 1
  rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
  linarith only [Int.lt_floor_add_one (x i)]

lemma cross_right (G : Law d 1) (y : Vec d) (U : Line n d) :
    Affine fun x => G.cross y (U x) 0 :=
  Affine.sum univ _ fun _ => Affine.sum univ _ fun j => (line_affine U j).mul_left _

lemma cross_left (G : Law d 1) (y : Vec d) (U : Line n d) :
    Affine fun x => G.cross (U x) y 0 :=
  Affine.sum univ _ fun i => Affine.sum univ _ fun _ =>
    ((line_affine U i).mul_left _).mul_right _

lemma translate_cost (G : Law d 1) (x y : Vec d) (E K A : Line n d) :
    Affine (fun z => correction G (E z+x) (K z) (A z+y) 0 -
      correction G (E z) (K z) (A z) 0) := by
  have he (z : Pt n) :
      correction G (E z+x) (K z) (A z+y) 0 - correction G (E z) (K z) (A z) 0 =
        G.cross (E z) y 0 + G.cross x (K z) 0 + G.cross x (A z) 0 +
        G.cross x y 0 + G.cross (K z) y 0 := by
    simp only [correction,cross_sum,cross_sum',Pi.add_apply]
    ring
  simp_rw [he]
  exact ((((cross_left G y E).add (cross_right G x K)).add
    (cross_right G x A)).add (.const _)).add (cross_left G y K)

end DE
end FourTerm
