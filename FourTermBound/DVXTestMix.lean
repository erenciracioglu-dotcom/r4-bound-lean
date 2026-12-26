module

public import FourTermBound.DVXModeDiff
public import FourTermBound.DVXMixControls

@[expose] public section

/-!
# A test along an orbit is a mixture of functions with differences in the hull

Written by Claude (step C2 for `SampleContacts`, the slice side by differencing).
For a test `F` with `Data F b` and an orbit `g`, the function `z ↦ g.test F z` is
within `exp (-E₁)` of a sum of at most `exp (14*b*E₁)` vertical modes along `g`,
and each of them has its differences in the hull of linear phases (`mode_diff`).
-/

noncomputable section

namespace FourTerm

open Real Finset
open scoped Classical

set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DX

open Grid DJ
open scoped ComplexConjugate

variable {m d k : ℕ} {F : Test d k}

/-- Every test along an orbit lies in the class `MixTest`, with explicit sizes. -/
theorem test_mix {b b' E₁ B E : ℝ} (hb : 100 ≤ b) (h : Data F b) (g : Orbit m d k)
    (hE₁ : b ≤ E₁) (hb' : b ≤ b') (hs : 7*E₁ ≤ b'^5) (hB : 100 ≤ B) (hbB : b ≤ B)
    (hΛ : 2 + 2 * exp b' + 8 * (b * (b * (b * (exp (b'^5) * exp b)))) ≤ 2 * exp B)
    (hE : B ≤ E) :
    MixTest m (exp (14*b*E₁)) (4 * exp (14*b*E) + 2) (4 * exp (-E)) (exp (-E₁))
      (fun z => ((g.test F z : ℝ) : ℂ)) := by
  have hb0 : 0 ≤ b := by linarith only [hb]
  obtain ⟨rows,T,hmode,hcard,happ⟩ := sharp_expansion hb h hE₁ hb' hs
  have hS : ∀ u ∈ rows, ∀ v' : Vec d, Bounded v' 1 →
      (∑ l, |kappa F.G u v' l|) ≤ b * (b * (b * (exp (b'^5) * exp b))) := by
    intro u hu v' hv
    refine (kappa_sum_le (exp_pos _).le (exp_pos _).le (hmode u hu).small h.coeff hv).trans ?_
    have hd : (d:ℝ) ≤ b := h.horiz
    have hk : (k:ℝ) ≤ b := h.central
    have hpos : 0 ≤ exp (b'^5) * exp b := by positivity
    have h₁ : (d:ℝ) * (exp (b'^5) * exp b) ≤ b * (exp (b'^5) * exp b) :=
      mul_le_mul_of_nonneg_right hd hpos
    have h₂ : (k:ℝ) * ((d:ℝ) * (exp (b'^5) * exp b)) ≤ b * (b * (exp (b'^5) * exp b)) :=
      mul_le_mul hk h₁ (by positivity) hb0
    exact mul_le_mul hd h₂ (by positivity) hb0
  show (∀ z : Pt m, ‖((g.test F z : ℝ) : ℂ)‖ ≤ 1) ∧ MixHull m _ _ _ _ _
  refine ⟨fun z => ?_,?_⟩
  · rw [Complex.norm_real,Real.norm_eq_abs]
    show |F.F (g.X z) (g.Z z)| ≤ 1
    exact abs_le.mpr ⟨by linarith only [(F.cap (g.X z) (g.Z z)).1],(F.cap (g.X z) (g.Z z)).2⟩
  · show ∃ (N : ℕ) (w : Fin N → ℂ) (Tm : Fin N → Pt m → ℂ), (∑ j, ‖w j‖) ≤ _ ∧
      (∀ j, DiffHull m _ _ (Tm j)) ∧ ∀ z, ‖((g.test F z : ℝ) : ℂ) - ∑ j, w j * Tm j z‖ ≤ _
    refine ⟨rows.card,fun _ => 1,fun j => modeValue g (rows.equivFin.symm j).1
      (T (rows.equivFin.symm j).1),?_,fun j => ?_,fun z => ?_⟩
    · simp only [norm_one,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
      exact hcard
    · exact mode_diff (hmode _ (rows.equivFin.symm j).2) g (hS _ (rows.equivFin.symm j).2) h.horiz hB
        (h.horiz.trans hbB) hΛ hE
    · have hsum : ∑ j : Fin rows.card, (1:ℂ) * modeValue g (rows.equivFin.symm j).1
          (T (rows.equivFin.symm j).1) z =
          ∑ u ∈ rows, T u (g.X z) * wave (rowValue u (g.Z z)) := by
        simp only [one_mul]
        exact (Equiv.sum_comp rows.equivFin.symm
          (fun x : rows => T x.1 (g.X z) * wave (rowValue x.1 (g.Z z)))).trans
          (Finset.sum_coe_sort rows (fun u => T u (g.X z) * wave (rowValue u (g.Z z))))
      rw [hsum]
      exact happ (g.X z) (g.Z z)

end DX

end FourTerm
