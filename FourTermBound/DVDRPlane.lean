module

public import FourTermBound.DVDRWindow

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Local MeasureTheory Filter CX
namespace DR
variable {a m : ℕ} {i : Fin a} {x y r d L : ℝ}

/-- The two independent unprimed variables per output after fixing
the primed coordinates and all unused variables. -/
structure Plane (a : ℕ) where
  c : Vec a
  slope : Vec a
  second : Vec a

namespace Plane
variable (A : Plane a) {p q t : Vec a}

structure Good (d : ℝ) : Prop where
  large : 1 ≤ d
  primary : ∀ i, A.slope i ≠ 0
  other : ∀ i, A.second i ≠ 0
  gain : ∀ i, |A.slope i|⁻¹ ≤ d
  gain' : ∀ i, |A.second i|⁻¹ ≤ d

def solve (p t : Vec a) : Vec a := fun i => (p i-A.c i-A.second i*t i)/A.slope i

def apply (s t : Vec a) : Vec a := fun i => A.c i+A.second i*t i+A.slope i*s i

def jac := ∏ i, |A.slope i|⁻¹

lemma jac_nonneg : 0 ≤ A.jac := by unfold jac; positivity

lemma jac_le (h : A.Good d) : A.jac ≤ d^a := by
  unfold jac
  apply (Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => h.gain i)).trans
  simp

lemma solve_cont (p : Vec a) : Continuous (A.solve p) := by
  unfold solve
  fun_prop

lemma reconstruct (h : A.Good d) (p t : Vec a) : A.apply (A.solve p t) t = p := by
  ext i
  simp only [apply,solve,mul_div_cancel₀ _ (h.primary i)]
  ring

lemma solve_eq (h : A.Good d) (p t : Vec a) (i : Fin a) :
    A.slope i * A.solve p t i = p i - A.c i - A.second i*t i :=
  mul_div_cancel₀ _ (h.primary i)

lemma solve_move (h : A.Good d) (t : Vec a) (hpq : ∀ i, |p i-q i| ≤ r) (i : Fin a) :
    |A.solve p t i - A.solve q t i| ≤ d*r := by
  rw [solve,solve,← sub_div,sub_sub_sub_cancel_right,sub_sub_sub_cancel_right,abs_div,
    div_eq_inv_mul]
  exact (mul_le_mul_of_nonneg_left (hpq i) (by positivity)).trans
    (mul_le_mul_of_nonneg_right (h.gain i) ((abs_nonneg _).trans (hpq i)))

def edge (p : Vec a) (b : ℝ) : Vec a :=
  fun i => (p i - A.c i - A.slope i*b) / A.second i

def bands (p : Vec a) (s : ℝ) : Set (Vec a) :=
  (⋃ i, window i (A.edge p 0 i) s) ∪ (⋃ i, window i (A.edge p 1 i) s)

lemma bands_meas (p : Vec a) (s : ℝ) : MeasurableSet (A.bands p s) :=
  (MeasurableSet.iUnion fun i => window_meas i _ _).union
    (MeasurableSet.iUnion fun i => window_meas i _ _)

lemma bands_mass (p : Vec a) (hr : 0 ≤ r) :
    (cubeLaw a).real (A.bands p r) ≤ 4*a*r := by
  apply (measureReal_union_le _ _).trans
  apply (add_le_add (windows_mass _ hr) (windows_mass _ hr)).trans
  exact le_of_eq (by ring)

end Plane
end DR
end FourTerm
