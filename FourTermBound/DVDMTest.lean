module

public import FourTermBound.DVFejer

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DM
open Grid Local Fourier
variable {I : Box} {d n : ℕ} {U : Fiber I d} {b : ℝ}

/-- Normalized periodic functions for the DM site comparison. -/
structure Smooth (F : Vec d → ℝ) (b : ℝ) : Prop where
  dim : (d:ℝ) ≤ b
  cap : ∀ x, 0 ≤ F x ∧ F x ≤ 1
  per : Periodic F
  lip : Lip F (exp b)

namespace Smooth
variable {F : Vec d → ℝ}

def test (h : Smooth F b) : Test 0 d where
  G := ⟨0,by simp⟩
  F := fun _ z => F z
  cap := fun _ => h.cap
  invariant := by
    intro x z a c
    apply h.per
    intro i
    exact ⟨c i, by simp [Law.cross,asReal]⟩

lemma data (h : Smooth F b) (hb : 100 ≤ b) : Data h.test b := by
  refine ⟨by linarith,by simp; linarith,h.dim,fun _ i => Fin.elim0 i,?_⟩
  intro _ _ z w r hr _ _ _ _ _ hl
  exact h.lip z w r hr hl

lemma expand (h : Smooth F b) (hb : 100 ≤ b) :
    ∃ (s : Finset (Pt d)) (c : Pt d → ℂ), (s.card:ℝ) ≤ exp (b^6) ∧
      (∀ u ∈ s, smallRow u (exp (b^5)) ∧ ‖c u‖ ≤ 1) ∧
      ∀ z, ‖(F z:ℂ) - ∑ u ∈ s, c u * character u z‖ ≤ exp (-(b^4)) := by
  obtain ⟨A⟩ := Fejer.vertical (C:=100) le_rfl 0 d h.test b (by simpa using hb) (h.data hb)
  exact ⟨A.rows,fun u => A.T u 0,A.count,
    fun u hu => ⟨(A.modes u hu).small,(A.modes u hu).cap _⟩,A.approx 0⟩

end Smooth
end DM
end FourTerm
