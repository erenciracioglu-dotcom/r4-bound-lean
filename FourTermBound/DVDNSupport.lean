module

public import FourTermBound.DVDNDisplacement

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

/-- A complete closed-support inverse estimate for the revised DN centers. -/
theorem repaired (ht : 0 < τ) (h : Admissible τ δ X Y) :
    (spatial δ X Y).det ≠ 0 ∧
    ∀ i, ∑ j, |(spatial δ X Y)⁻¹ i j| ≤ 8/τ :=
  ⟨h.narrow.det ht,h.narrow.inverse ht⟩

lemma sigma_tau (hb : 100 ≤ B p) : sigma p ≤ tau (B p) := by
  rw [sigma,tau,exp_le_exp]
  exact neg_le_neg (E_size hb).2

lemma other_displacement {m l : ℕ} {σ : ℝ} (hs : 0 < σ) (hστ : σ ≤ τ)
    (hm : 0 < m) (hl : l ≤ m) {v u : Fin l → ℝ}
    (hv : ∀ j, |v j| ≤ 2*(σ/(100*m))) (hu : ∀ j, |u j| ≤ 2) :
    |∑ j, v j * u j| ≤ τ/25 := by
  have hh := sum_le_sum (s:=univ) (fun j _ => hv j)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  apply (linear_cost hu).trans
  apply (mul_le_mul_of_nonneg_right (hh.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hl) (by positivity))) (by norm_num)).trans
  rw [show (m:ℝ)*(2*(σ/(100*m)))*2 = σ/25 by field_simp;ring]
  linarith only [hστ]

theorem Narrow.inside (h : Narrow τ A) (ht : 0 < τ) (i : Fin n)
    {β θ : Fin 32 → ℝ} {s : Fin n → ℝ}
    (he : ∀ j, |β j| ≤ 2*jitter τ n)
    (hs : ∀ j, |s j| ≤ 2) (hθ : ∀ j, |θ j| ≤ 2)
    {x z r : ℝ} (hx : 4*τ ≤ x ∧ x ≤ 1-4*τ) (hz : |z| ≤ τ) (hr : |r| ≤ τ/25) :
    0 < x + z + (A.mulVec s i + ∑ j, β j * θ j) + r ∧
      x + z + (A.mulVec s i + ∑ j, β j * θ j) + r < 1 := by
  have hg := abs_le.mp (h.displacement ht i he hs hθ)
  constructor <;> linarith only [ht,hx.1,hx.2,abs_le.mp hz,abs_le.mp hr,hg]

/-- The entire second root interval remains available at an interior
normalized site, for any fixed admissible directional displacement. -/
lemma full_band {x z d r : ℝ} (ht : 0 < τ) (hx : 6*τ ≤ x ∧ x ≤ 1-6*τ)
    (hz : |z| ≤ τ) (hd : |d| ≤ 3*τ/4) (hr : |r| ≤ τ/25) :
    4*τ ≤ x-z-d-r ∧ x-z-d-r ≤ 1-4*τ := by
  constructor <;> linarith only [ht,hx.1,hx.2,abs_le.mp hz,abs_le.mp hd,abs_le.mp hr]

end DN
end FourTerm
