module

public import FourTermBound.DVCZInstance
public import FourTermBound.DVDCInputs

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace CZ
open ShiftRoth
set_option exponentiation.threshold 4096
variable {G : Type} [Fintype G] [AddCommGroup G]
variable {Γ Λ : Finset (CharG G)} {a L b r u w K p : ℝ}
variable {A C U P : Finset G} {m n : ℕ}

variable {x y : G}

variable {η R η' : ℝ} {f : G → ℝ}

variable {μ : Law G} {t c τ : ℝ}

variable {β D E : ℝ}

variable {F : G → ℝ} {V W B : Finset G}

variable {z s : G}

variable {β' q : ℝ} {Q : Finset G}

open ShiftRoth.Pair ShiftRoth.Pair.Optimize
local notation "av" => ShiftRoth.avg
variable {h d M : ℝ}

variable {ρ κ σ θ : ℝ}

variable {H R' : ℝ}

variable {k : ℕ} {δ : ℝ}

variable {b' v : ℝ} {J : Step G}

open ShiftRoth.Pair.Optimize.Levels

variable {ε : ℝ} {D' : ℕ}

def margin (H : ℝ) := H⁻¹/100
def priceFloor (H : ℝ) := 10^8*(factor (2*copiesCount (margin H)))^5

lemma positive_margin (hh : 1 ≤ H) : 0 < margin H := by
  have hp : 0 < H := by linarith only [hh]
  unfold margin
  positivity

lemma margin_cap (hh : 1 ≤ H) : margin H ≤ 1/100 :=
  div_le_div_of_nonneg_right (inv_le_one_of_one_le₀ hh) (by norm_num)

lemma cube_cap (hh : 1 ≤ H) (he : 0 ≤ ε) (hs : ε ≤ margin H / 16) :
    (1+ε)^3 ≤ 1 + margin H/2 := by
  have hh' : ε ≤ 1 := by linarith only [hs,margin_cap hh]
  have h₂ := mul_le_of_le_one_right he hh'
  have h₃ := mul_le_of_le_one_right (sq_nonneg ε) hh'
  linarith only [h₂,h₃,hs,he]

theorem linear_test (hh : 1 ≤ H) (he : 0 ≤ ε) (hs : ε ≤ margin H/16)
    (ha : priceFloor H ≤ a) (hv : 1 ≤ v) :
    DC.Smooth G H ε v (DC.price a v) := by
  let k := copiesCount (margin H)
  let m := 2*k
  have h : Batch (margin H) v (factor m*v) m k :=
    ⟨positive_margin hh,margin_cap hh,hv,rfl,rfl,rfl⟩
  intro f hf hc
  have ht := h.priced (h.fee_ceiling ha) hf hc (cube_cap hh he hs)
  rwa [margin,show 100*(H⁻¹/100)=H⁻¹ by ring] at ht

/-- CZ in the constant-baseline form required by the DC reduction. -/
theorem verified_linear (D : ℕ) (hh : 2 ≤ H) (he : 0 ≤ ε)
    (hs : ε ≤ margin H/16) (ha : priceFloor H ≤ a) : DC.LinearInput D a H ε := by
  intro J N _ _ t _ _
  exact linear_test (by linarith only [hh]) he hs ha
    (by linarith only [(DC.broad hh (DC.length_large t)).1])

end CZ
end FourTerm
