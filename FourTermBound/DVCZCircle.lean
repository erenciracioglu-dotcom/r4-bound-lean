module

public import FourTermBound.DVDCAffineLift
public import FourTermBound.AEBall

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace CZ
open ShiftRoth Grid
set_option exponentiation.threshold 4096
variable {G : Type} [Fintype G] [AddCommGroup G]
variable {Γ Λ : Finset (CharG G)} {a L b r u w K p : ℝ}
variable {A C U P : Finset G} {m n : ℕ}

variable {x y : G} {z v : Vec m}

def entry (Γ : Finset (CharG G)) (i : Fin Γ.card) : CharG G :=
  (Γ.equivFin.symm i).val

omit [Fintype G] in
lemma entry_mem (i : Fin Γ.card) : entry Γ i ∈ Γ := (Γ.equivFin.symm i).property

omit [Fintype G] in
lemma entry_onto (χ : CharG G) (hχ : χ ∈ Γ) : ∃ i, entry Γ i = χ := by
  refine ⟨Γ.equivFin ⟨χ,hχ⟩,?_⟩
  simp [entry]

def data (Γ : Finset (CharG G)) (x : G) : Vec Γ.card :=
  fun i => (entry Γ i x).arg / (2*π)

lemma value (Γ : Finset (CharG G)) (x : G) (i : Fin Γ.card) :
    wave (data Γ x i) = entry Γ i x := by
  rw [wave,data,mul_div_cancel₀ _ (by positivity)]
  simpa only [char_norm,Complex.ofReal_one,one_mul] using
    (Complex.norm_mul_exp_arg_mul_I (entry Γ i x))

lemma constant_step (Γ : Finset (CharG G)) (x y z : G) :
    DC.ByInt (data Γ (x+y)-data Γ x) (data Γ (z+y)-data Γ z) := by
  have he (i : Fin Γ.card) (u : G) : wave (data Γ (u+y) i-data Γ u i) = entry Γ i y := by
    apply mul_right_cancel₀ (DC.wave_char.ne (data Γ u i))
    rw [← wave.add,sub_add_cancel,value,value,AddChar.map_add_eq_mul,mul_comm]
  choose b hb using fun i => DC.angle_equal ((he i x).trans (he i z).symm)
  exact ⟨b,funext hb⟩

end CZ
end FourTerm
