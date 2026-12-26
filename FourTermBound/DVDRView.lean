module

public import FourTermBound.DVDRPlane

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

open DT

lemma in_box {z : Vec a} : UnitBox z ↔ z ∈ Set.Icc (0:Vec a) 1 :=
  ⟨fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩,fun h i => ⟨h.1 i,h.2 i⟩⟩

lemma ae_box : ∀ᵐ z ∂cubeLaw a, UnitBox z := in_cube.mono fun _ h => in_box.mpr h

structure View (a m : ℕ) where
  A : Plane a
  join : Vec a → Vec a → Vec m
  measurable : Measurable (Function.uncurry join)
  inside : ∀ s t, UnitBox s → UnitBox t → UnitBox (join s t)
  close : ∀ s s' t r, 0 ≤ r → (∀ i, |s i-s' i| ≤ r) → ∀ k, |join s t k - join s' t k| ≤ r

namespace View
variable (V : View a m) {g : Vec m → ℝ}

def value (g : Vec m → ℝ) (p t : Vec a) :=
  if UnitBox (V.A.solve p t) then g (V.join (V.A.solve p t) t) else 0

lemma value_meas (hg : Measurable g) (p : Vec a) : Measurable (V.value g p) := by
  have he : MeasurableSet {t | UnitBox (V.A.solve p t)} := by
    simp only [in_box]
    exact (V.A.solve_cont p).measurable measurableSet_Icc
  exact Measurable.ite he (hg.comp (V.measurable.comp
    ((V.A.solve_cont p).measurable.prodMk measurable_id))) measurable_const

lemma value_cap (hb : ∀ z, |g z| ≤ 1) (p t : Vec a) : |V.value g p t| ≤ 1 := by
  unfold value
  split
  · exact hb _
  simp

lemma value_int (hg : Measurable g) (hb : ∀ z, |g z| ≤ 1) (p : Vec a) :
    Integrable (V.value g p) (cubeLaw a) :=
  (integrable_const (1:ℝ)).mono' (V.value_meas hg p).aestronglyMeasurable
    (Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact V.value_cap hb p t)

def read (g : Vec m → ℝ) (p : Vec a) :=
  V.A.jac * ∫ t, V.value g p t ∂cubeLaw a

lemma read_cap (hb : ∀ z, |g z| ≤ 1) (p : Vec a) : |V.read g p| ≤ V.A.jac := by
  rw [read,abs_mul,abs_of_nonneg V.A.jac_nonneg]
  apply mul_le_of_le_one_right V.A.jac_nonneg
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le_const (C:=1) _).trans
  · simp
  exact Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact V.value_cap hb p t

end View
end DR
end FourTerm
