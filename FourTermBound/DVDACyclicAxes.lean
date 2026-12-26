module

public import FourTermBound.DVDAMissingSums
public import FourTermBound.DVWave
public import Mathlib.Data.ZMod.Basic

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DA.Lattice
open ShiftRoth
variable {q d : ℕ} [NeZero q] {w : ℝ}

/-- Real lift of a character on a cyclic group, evaluated on arbitrary integers. -/
lemma slope (χ : CharG (ZMod q)) :
    ∃ θ : ℝ, ∀ z : ℤ, χ z = wave ((z:ℝ)*θ) := by
  obtain ⟨c,hc⟩ := (Complex.norm_eq_one_iff _).mp (char_norm χ 1)
  refine ⟨c/(2*π),fun z => ?_⟩
  have he : (z:ZMod q) = z • (1:ZMod q) := by simp
  rw [he,χ.map_zsmul_eq_zpow,← hc,wave,← Complex.exp_int_mul]
  congr 1
  rw [show 2*π*((z:ℝ)*(c/(2*π))) = (z:ℝ)*c by
    field_simp]
  push_cast
  ring

def list (Γ : Finset (CharG (ZMod q))) (i : Fin Γ.card) :=
  (Γ.equivFin.symm i).val

omit [NeZero q] in
lemma listed (Γ : Finset (CharG (ZMod q))) (i : Fin Γ.card) : list Γ i ∈ Γ :=
  (Γ.equivFin.symm i).property

omit [NeZero q] in
lemma cover (Γ : Finset (CharG (ZMod q))) (χ) (hχ : χ ∈ Γ) :
    ∃ i, list Γ i = χ := by
  exact ⟨Γ.equivFin ⟨χ,hχ⟩,by simp [list]⟩

end DA.Lattice
end FourTerm
