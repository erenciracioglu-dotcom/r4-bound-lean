module

public import FourTermBound.DVDNCenterHit

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DN
variable {p d C : ℕ} {w t c δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

variable {n a l m : ℕ} {b : ℝ}

open DT

variable {A : Chart p w U}

open MeasureTheory

abbrev Center (U : Fiber I d) := {y : Vec d // U.W.mem y}

/-- A choice of representatives for the center average, charts at
each center and the corresponding laws. The proof below requires
only the one-site comparison, for which DN integrates over Haar
on W modulo its integer lattice and takes representatives in W. -/
structure Family (p : ℕ) (w : ℝ) {I : Box} {d : ℕ} (U : Fiber I d) where
  ν : Measure (Center U)
  prob : IsProbabilityMeasure ν
  reference : Chart p w U
  atlas : Center U → Chart p w U
  at_center : ∀ y, (atlas y).b = y.val
  law : ∀ y, Rule (Drawn (atlas y))

namespace Family

variable (F : Family p w U)

def eval (g : Pt I.n → ℝ) (y : Center U) := (F.law y).apply (mean g)

def Compares (call : Call p C δ w t I f U) : Prop :=
  ∀ g : Pt I.n → ℝ, (∀ i ∈ I.sites, 0 ≤ g i ∧ g i ≤ 1) →
    Integrable (F.eval g) F.ν ∧
    |(∫ y, F.eval g y ∂F.ν) - F.reference.baseMean call g| ≤ exp (-(P p^6))

def Works (call : Call p C δ w t I f U) (y : Center U) : Prop :=
  (F.law y).apply (fun _ => 1) = 1 ∧ Located (F.law y) ∧
  Dominated call (F.law y) ∧ Compare call (F.law y) ∧ Returns (F.law y)

theorem select (call : Call p C δ w t I f U) (hδ : 0 < δ) (ht : δ ≤ 1/2)
    (hm : F.Compares call) (hw : ∀ᵐ y ∂F.ν, F.Works call y) :
    ∃ y, F.Works call y ∧ (1-δ/4)*t ≤ F.eval f y := by
  obtain ⟨hi,hx⟩ := hm _ (core_range call)
  obtain ⟨hj,hy⟩ := hm (region p w U) (fun i _ => region_range _ _ _ i)
  have he := mixed_margin F.reference call hδ ht hx hy
  rw [← integral_const_mul] at he
  by_contra hn
  apply he.not_ge
  apply integral_mono_ae hi (hj.const_mul _)
  filter_upwards [hw] with y h
  exact le_of_not_gt fun hh => hn ⟨y,h,hit_to_mean call ht h.2.1 h.1 hh⟩

end Family
end DN
end FourTerm
