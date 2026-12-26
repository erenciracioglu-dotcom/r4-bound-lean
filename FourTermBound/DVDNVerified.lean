module

public import FourTermBound.DVDNSupport

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DN
variable {n : ℕ} {τ : ℝ} {δ : Fin n → ℝ}

attribute [local irreducible] K E B P T
variable {p : ℕ} {I : Box}

variable {A : RealSquare n} {X Y : Draw n}

/-- DN §2 with the modified diagonal centers. The inverse bound holds
even at the endpoints and there are strict interior draws. -/
theorem correction (hb : 100 ≤ B p) (hn : (I.n:ℝ) ≤ B p)
    (hl : I.Long (K p^10)) :
    (∃ X Y, Inside (tau (B p)) (tau (B p)/4) (mesh p I) X Y) ∧
    ∀ X Y, Admissible (tau (B p)) (mesh p I) X Y →
      (spatial (mesh p I) X Y).det ≠ 0 ∧
      ∀ i, ∑ j, |(spatial (mesh p I) X Y)⁻¹ i j| ≤ 10*I.n / tau (B p) := by
  refine ⟨nonempty_at_scale hb hn hl,?_⟩
  intro X Y h
  have ht : 0 < tau (B p) := exp_pos _
  obtain ⟨hd,hr⟩ := repaired ht h
  refine ⟨hd,fun i => (hr i).trans (div_le_div_of_nonneg_right ?_ ht.le)⟩
  have ho : (1:ℝ) ≤ I.n := by exact_mod_cast (show 1 ≤ I.n by have := i.isLt;omega)
  linarith only [ho]

end DN

end FourTerm
