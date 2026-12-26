module

public import FourTermBound.DVDFMoment

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DF.Tensor
variable {q k : ℕ} {w x L U R : ℝ}

/-- The elementary power bound only needs nonnegative weights, with no
lower bound on the mass of a physical atom. -/
lemma one_power (hq : 0 < q) (he : Even q) (hL : 0 ≤ L)
    (hw : 0 ≤ w) (hc : w ≤ 4^q) (x : ℝ) :
    w*x*L^q ≤ 4*L*(w*L^q + x^q) := by
  have hp : 0 ≤ x^q := he.pow_nonneg _
  have ht : 0 ≤ 4*L := by positivity
  by_cases hx : x ≤ 4*L
  · calc
      _ ≤ w*(4*L)*L^q := by gcongr
      _ = 4*L*(w*L^q) := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right hp
  have hh := ht.trans (le_of_not_ge hx)
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  calc
    _ ≤ 4^(d+1)*x*L^(d+1) := by gcongr
    _ = 4*L*((4*L)^d*x) := by rw [mul_pow,pow_succ,pow_succ]; ring
    _ ≤ 4*L*(x^d*x) := by gcongr; exact le_of_not_ge hx
    _ ≤ _ := by rw [← pow_succ]; gcongr; exact le_add_of_nonneg_left (by positivity)

variable {Ω : Type} {ν : Measure Ω} {a b : Ω → ℝ}
def mass (ν : Measure Ω) (a : Ω → ℝ) := ∑ z ∈ ν.atoms, ν.mass z * a z

lemma power_sum (hq : 0 < q) (he : Even q) (hL : 1 ≤ L)
    (hw : ∀ z ∈ ν.atoms, 0 ≤ a z ∧ a z ≤ 4^q) (ha : mass ν a ≤ 1)
    (hb : mass ν (fun z => b z^q) ≤ L^q + 1) : mass ν (fun z => a z*b z) ≤ 12*L := by
  have ht : 0 < L := zero_lt_one.trans_le hL
  have hh : 1 ≤ L^q := one_le_pow₀ hL
  apply le_of_mul_le_mul_right _ (pow_pos ht q)
  calc
    _ ≤ 4*L*(mass ν a*L^q + mass ν (fun z => b z^q)) := by
      simp only [mass,sum_mul,← sum_add_distrib,mul_sum]
      apply sum_le_sum
      intro z hz
      convert mul_le_mul_of_nonneg_left (one_power hq he ht.le (hw z hz).1 (hw z hz).2 (b z))
        (ν.pos z hz) using 1 <;> ring
    _ ≤ 4*L*(1*L^q + (L^q+1)) := by gcongr
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hh ht.le]

end DF.Tensor
end FourTerm
