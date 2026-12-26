module

public import FourTermBound.DVPackEvent
public import FourTermBound.DVDNParameterBox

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

open Cubes Cubes.Count
variable {j q : ℕ} {V : Progressions A.total} {s : ℝ}

lemma actual_count (h : 100 ≤ B p) : 40000 ≤ pairs p ∧ (pairs p:ℝ) ≤ exp (B p) := by
  have ht : 2 ≤ p := by
    by_contra! hh
    have hp : (p:ℝ) ≤ 1 := by exact_mod_cast (show p ≤ 1 by omega)
    have he : B p ≤ 1 := by rw [B]; exact pow_le_one₀ (Nat.cast_nonneg _) hp
    linarith only [he,h]
  constructor
  · rw [pairs]
    exact (by decide : 40000 ≤ (2:ℕ)^16).trans
      ((Nat.pow_le_pow_left ht 16).trans
        (Nat.pow_le_pow_right (by omega : 0 < p) (by decide : 16 ≤ 160)))
  apply le_trans _ (show B p ≤ exp (B p) by linarith only [add_one_le_exp (B p)])
  rw [pairs,B,Nat.cast_pow]
  exact pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ p by omega)) (by decide)

namespace Sheets
variable (Z : Sheets p w U A.b)

theorem valid (e : Fin Z.n → Fin A.total)
    (he : ∀ i, A.sides (e i) = side (B p) Z.R Z.N i)
    (hj : j ≤ 3) (hv : DI.Slice b A.box V) (hb : B p ≤ b)
    (hs : b ≤ s) (i : Fin Z.a) :
    Series.Valid (Series.unitBlock Z.R (block V e) j i)
      ⌊exp (-B p)*Z.N i⌋₊ (Z.N i^2) s := by
  obtain ⟨hl,hl'⟩ := actual_count A.big
  change Series.Valid (Series.input V j (e (Z.R.r i)) (fun k => e (Z.R.x i k))
      (fun k => e (Z.R.y i k))) _ _ _
  apply Series.usable hv hj A.big hb hs (Z.size i) hl hl'
  · change (A.sides (e _) : ℝ) ≤ _
    rw [he,side,unit_r]
    have hh : 0 < Z.N i := (exp_pos _).trans_le (Z.size i)
    exact (Nat.floor_le (by positivity)).trans
      (mul_le_of_le_one_left (sq_nonneg _) (exp_le_one_iff.mpr (by linarith only [A.big])))
  · intro k
    exact (he _).trans (by rw [side,unit_x])
  intro k
  exact (he _).trans (by rw [side,unit_y])

end Sheets
end DN
end FourTerm
