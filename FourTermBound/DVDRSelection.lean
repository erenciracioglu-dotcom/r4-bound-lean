module

public import FourTermBound.DVDRVersion
public import FourTermBound.DVDRRect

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

variable {l : ℕ} {κ : ℝ} {V : Vec m → View a m}

/-- For each real output the primary slope is largest. After discarding
its index the secondary slope dominates every remaining slope. The
primed coordinates are distinct within each output. -/
structure Selection (V : Vec m → View a m) (l : ℕ) (κ : ℝ) where
  coord : Fin a → Fin l → Fin m
  sep : ∀ i, Function.Injective (coord i)
  center : Fin a → Vec l
  meas : ∀ i, Measurable (fun x => (V x).A.second i)
  top : ∀ x i, |(V x).A.second i| ≤ |(V x).A.slope i|
  next : ∀ x i, ∃ j, ∀ k, k ≠ j →
      κ * |x (coord i k) - center i k| ≤ |(V x).A.second i|

namespace Selection
variable (H : Selection V l κ)

def options (V : Vec m → View a m) (i : Option (Fin a)) (x : Vec m) : ℝ :=
  match i with
  | none => 1
  | some j => |(V x).A.second j|⁻¹

def factor (V : Vec m → View a m) (x : Vec m) :=
  univ.sup' univ_nonempty (fun i => options V i x)

lemma factor_one (V : Vec m → View a m) (x : Vec m) : 1 ≤ factor V x :=
  Finset.le_sup' (fun i => options V i x) (mem_univ none)

lemma factor_le (V : Vec m → View a m) (x : Vec m) (i : Fin a) :
    |(V x).A.second i|⁻¹ ≤ factor V x :=
  Finset.le_sup' (fun j => options V j x) (mem_univ (some i))

include H in
lemma factor_meas : Measurable (factor V) := by
  unfold factor
  simp_rw [Finset.sup'_univ_eq_ciSup]
  apply Measurable.iSup
  intro i
  cases i with
  | none => exact measurable_const
  | some j =>
    change Measurable (fun x => |(V x).A.second j|⁻¹)
    simp only [← Real.norm_eq_abs]
    exact (H.meas j).norm.inv

lemma large_factor {x : Vec m} (hr : 1 < r) (h : r ≤ factor V x) :
    ∃ i, |(V x).A.second i| ≤ r⁻¹ := by
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' univ_nonempty (fun j => options V j x)
  unfold factor at h
  rw [hi] at h
  cases i with
  | none => exact (hr.not_ge h).elim
  | some j =>
    refine ⟨j,?_⟩
    rcases (abs_nonneg ((V x).A.second j)).eq_or_lt with he|he
    · rw [← he]
      positivity
    exact (le_inv_comm₀ (by linarith only [hr]) he).mp h

end Selection
end DR
end FourTerm
