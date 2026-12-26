module

public import FourTermBound.DVXAnchorCell

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open scoped ComplexConjugate
open Grid Matrix
namespace DX
open DG DG.Pairing DC
variable {J : Box} {b : ℝ} {d : ℕ}

lemma box_card_one (m : Fin d → ℕ) :
    (Progression.box m 1).card = ∏ j, (2 * m j + 1) := by
  unfold Progression.box
  rw [Fintype.card_piFinset]
  apply prod_congr rfl
  intro j _
  rw [one_mul,Int.floor_natCast,Int.card_Icc]
  omega

/-- A cell has at most as many points as the cyclic group. -/
lemma Cell.card_le (A : Cell J b) :
    (∏ j, (2 * (A.m j:ℝ) + 1)) ≤ Fintype.card (Residue J) := by
  have h1 : (Progression.box A.m 1).card ≤ (univ : Finset (Residue J)).card :=
    card_le_card_of_injOn (fun v : Pt A.d => project J (vecMul v A.V))
      (fun _ _ => mem_univ _)
      (A.inj.mono (coe_subset.mpr (Progression.box_mono (by norm_num))))
  rw [box_card_one,card_univ] at h1
  have h2 : ((∏ j, (2 * A.m j + 1) : ℕ) : ℝ) ≤ Fintype.card (Residue J) := by
    exact_mod_cast h1
  push_cast at h2
  exact h2

/-- The bound (9). If `ε` times the order of the group is at most the
product of the geometric sums of the overlap, then the angles are close to
integers on the scale of the sides of the cell, up to factors `r j ≥ 1`
whose product is at most `1/ε`. -/
theorem nine (A : Cell J b) (ζ : Residue J) (l : Pt A.d) {ε : ℝ} (hε : 0 < ε)
    (h : ε * Fintype.card (Residue J) ≤
      ∏ j, ‖∑ t ∈ Icc (max (-(A.m j:ℤ)) (-(A.m j:ℤ) - l j))
          (min (A.m j:ℤ) ((A.m j:ℤ) - l j)),
        wave ((rowAngle J A.V ζ j + bend A.Q l j) * (t:ℝ))‖) :
    ∃ r : Fin A.d → ℝ, (∀ j, 1 ≤ r j) ∧
      (∀ j, |residual (rowAngle J A.V ζ j + bend A.Q l j)| * (2 * (A.m j:ℝ) + 1) ≤ r j / 2) ∧
      ε * ∏ j, r j ≤ 1 := by
  have hN : (0:ℝ) < Fintype.card (Residue J) := by exact_mod_cast Fintype.card_pos
  have hpos (j : Fin A.d) : 0 < ‖∑ t ∈ Icc (max (-(A.m j:ℤ)) (-(A.m j:ℤ) - l j))
      (min (A.m j:ℤ) ((A.m j:ℤ) - l j)),
      wave ((rowAngle J A.V ζ j + bend A.Q l j) * (t:ℝ))‖ := by
    by_contra hc
    have hz := le_antisymm (not_lt.mp hc) (norm_nonneg _)
    rw [prod_eq_zero (mem_univ j) hz] at h
    exact absurd h (not_le.mpr (mul_pos hε hN))
  have hle (j : Fin A.d) : ‖∑ t ∈ Icc (max (-(A.m j:ℤ)) (-(A.m j:ℤ) - l j))
      (min (A.m j:ℤ) ((A.m j:ℤ) - l j)),
      wave ((rowAngle J A.V ζ j + bend A.Q l j) * (t:ℝ))‖ ≤ 2 * (A.m j:ℝ) + 1 := by
    have hcard : (Icc (max (-(A.m j:ℤ)) (-(A.m j:ℤ) - l j))
        (min (A.m j:ℤ) ((A.m j:ℤ) - l j))).card ≤ 2 * A.m j + 1 := by
      rw [Int.card_Icc]
      omega
    have hcast : ((Icc (max (-(A.m j:ℤ)) (-(A.m j:ℤ) - l j))
        (min (A.m j:ℤ) ((A.m j:ℤ) - l j))).card : ℝ) ≤ 2 * (A.m j:ℝ) + 1 := by
      exact_mod_cast hcard
    exact (geo_card _ _).trans hcast
  have hgeo (j : Fin A.d) : ‖∑ t ∈ Icc (max (-(A.m j:ℤ)) (-(A.m j:ℤ) - l j))
      (min (A.m j:ℤ) ((A.m j:ℤ) - l j)),
      wave ((rowAngle J A.V ζ j + bend A.Q l j) * (t:ℝ))‖ *
        |residual (rowAngle J A.V ζ j + bend A.Q l j)| ≤ 1/2 := by
    have h1 := geo_bound (rowAngle J A.V ζ j + bend A.Q l j)
      (max (-(A.m j:ℤ)) (-(A.m j:ℤ) - l j)) (min (A.m j:ℤ) ((A.m j:ℤ) - l j))
    have h2 := mul_le_mul_of_nonneg_left
      (wave.lower (rowAngle J A.V ζ j + bend A.Q l j)) (hpos j).le
    linarith only [h1,h2]
  refine ⟨fun j => (2 * (A.m j:ℝ) + 1) / ‖∑ t ∈ Icc (max (-(A.m j:ℤ)) (-(A.m j:ℤ) - l j))
      (min (A.m j:ℤ) ((A.m j:ℤ) - l j)),
      wave ((rowAngle J A.V ζ j + bend A.Q l j) * (t:ℝ))‖,
    fun j => (one_le_div (hpos j)).mpr (hle j),fun j => ?_,?_⟩
  · have hc0 : (0:ℝ) ≤ 2 * (A.m j:ℝ) + 1 := by positivity
    have h3 := mul_le_mul_of_nonneg_left (hgeo j) hc0
    rw [div_div,le_div_iff₀ (mul_pos (hpos j) two_pos)]
    linarith only [h3]
  · rw [prod_div_distrib,← mul_div_assoc,div_le_one (prod_pos fun j _ => hpos j)]
    exact (mul_le_mul_of_nonneg_left A.card_le hε.le).trans h

end DX
end FourTerm
