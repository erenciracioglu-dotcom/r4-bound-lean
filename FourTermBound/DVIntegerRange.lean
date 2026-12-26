module

public import FourTermBound.DVBox

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DN

def lattice (d c h : ℝ) := Icc ⌈(c-h)/d⌉ ⌊(c+h)/d⌋

variable {d c h : ℝ}

lemma mem_lattice (hd : 0 < d) (z : ℤ) :
    z ∈ lattice d c h ↔ |d*(z:ℝ)-c| ≤ h := by
  rw [lattice,mem_Icc,Int.ceil_le,Int.le_floor,div_le_iff₀ hd,le_div_iff₀ hd,abs_le]
  constructor <;> rintro ⟨hx,hy⟩ <;> constructor <;> linarith only [hx,hy]

lemma floor_count (a b : ℝ) : b-a-1 ≤ ((Icc ⌈a⌉ ⌊b⌋).card:ℝ) := by
  have h : ⌊b⌋+1-⌈a⌉ ≤ (↑(⌊b⌋+1-⌈a⌉).toNat:ℤ) := by omega
  rw [Int.card_Icc]
  have hh : (⌊b⌋:ℝ)+1-(⌈a⌉:ℝ) ≤ (↑(⌊b⌋+1-⌈a⌉).toNat:ℝ) := by exact_mod_cast h
  linarith only [Int.lt_floor_add_one b,Int.ceil_lt_add_one a,hh]

lemma lattice_count (d c h : ℝ) :
    2*(h/d)-1 ≤ ((lattice d c h).card:ℝ) := by
  apply le_trans _ (floor_count _ _)
  exact le_of_eq (by ring)

lemma lattice_lower {r : ℝ} (hr : 1 ≤ r) (hb : r ≤ h/d) :
    r ≤ ((lattice d c h).card:ℝ) := by
  linarith only [hr,hb,lattice_count d c h]

lemma lattice_nonempty (hh : 1 ≤ h/d) : (lattice d c h).Nonempty := by
  exact card_pos.mp (Nat.cast_pos.mp (zero_lt_one.trans_le (lattice_lower le_rfl hh)))

end DN
end FourTerm
