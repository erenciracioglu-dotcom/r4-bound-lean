module

public import FourTermBound.DVPivotSystem

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace Phase
variable {n k m d q : ℕ} {J : Box} {V : Progressions J.n} {b c L r : ℝ}
  {f : Pt J.n → ℝ} {a : Vec J.n} {i : Fin J.n}

def Coordinates (u : Pt n → Vec m) := ∀ i, Affine (fun x => u x i)

lemma apply_linear (T : Vec m →ₗ[ℝ] Vec d) (y : Vec m) (i : Fin d) :
    T y i = ∑ j, y j * T (Pi.single j 1) i := by
  have h : y = ∑ j, y j • (Pi.single j 1 : Vec m) := by
    ext j
    simp [Pi.single_apply]
  conv_lhs => rw [h,map_sum]
  simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

variable {u v : Pt n → Vec m}
lemma Coordinates.through (h : Coordinates u) (T : Vec m →ₗ[ℝ] Vec d) :
    Coordinates (fun x => T (u x)) := by
  intro i
  rw [show (fun x => T (u x) i) = fun x => ∑ j, u x j * T (Pi.single j 1) i from
    funext fun _ => apply_linear T _ i]
  exact Affine.sum univ _ (fun j => (h j).mul_right _)

lemma Coordinates.const (y : Vec m) : Coordinates (n:=n) (fun _ => y) :=
  fun _ => Affine.const _

lemma Coordinates.add (h : Coordinates u) (h' : Coordinates v) :
    Coordinates (fun x => u x + v x) := fun i => (h i).add (h' i)

lemma Coordinates.neg (h : Coordinates u) :
    Coordinates (fun x => -(u x)) := by
  intro i
  simpa only [zero_sub,Pi.neg_apply] using (Affine.const 0).sub (h i)

lemma Coordinates.row (h : Coordinates u) (p : Pt m) : Affine fun x => rowValue p (u x) :=
  Affine.sum univ _ (fun i => (h i).mul_left _)

lemma Coordinates.map_pair (h : Coordinates u)
    (T : Vec m →ₗ[ℝ] Vec d × Vec k) :
    Coordinates (fun x => (T (u x)).1) ∧ Coordinates (fun x => (T (u x)).2) :=
  ⟨h.through ((LinearMap.fst ℝ _ _).comp T), h.through ((LinearMap.snd ℝ _ _).comp T)⟩

end Phase
end FourTerm
