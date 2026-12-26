module

public import FourTermBound.DVXFlatTest

@[expose] public section

/-!
# The vertical expansion with a separate bound for the dimension

Written by Claude (step C2 for `SampleContacts`, the slice side by differencing).
`sharp_expansion` counts its rows with the data bound in the place of the
dimension. When the data bound is large only because the Lipschitz constant is
large, that count is too generous for the size bill. Here the number of central
coordinates has its own bound `D₀`.
-/

noncomputable section

namespace FourTerm

open Real Finset
open scoped Classical

set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DX

open Grid Fourier Integral DJ Fejer
open scoped ComplexConjugate

variable {d k : ℕ} {F : Test d k} {b b' E D₀ : ℝ}

/-- `sharp_expansion` with the number of rows counted through a bound `D₀` for
the number of central coordinates. -/
theorem sharp_expansion_dim (hb : 100 ≤ b) (h : Data F b) (hE : b ≤ E) (hb' : b ≤ b')
    (hs : 7*E ≤ b'^5) (hD : (k:ℝ) ≤ D₀) :
    ∃ (rws : Finset (Pt k)) (T : Pt k → Vec d → ℂ),
      (∀ u ∈ rws, Mode F b' u (T u)) ∧ (rws.card : ℝ) ≤ exp (14*D₀*E) ∧
      ∀ x z, ‖(F.F x z:ℂ) - ∑ u ∈ rws, T u x * wave (rowValue u z)‖ ≤ exp (-E) := by
  have hb0 : 0 ≤ b := by linarith only [hb]
  have hE0 : 0 ≤ E := by linarith only [hE,hb]
  have hD0 : 0 ≤ D₀ := (Nat.cast_nonneg k).trans hD
  obtain ⟨M,hMdef⟩ : ∃ M : ℕ, M = ⌈exp (3*E+3*b+3)⌉₊ := ⟨_,rfl⟩
  have h₀ : exp (3*E+3*b+3) ≤ M := by
    rw [hMdef]
    exact Nat.le_ceil _
  have hp : 0 < M := Nat.cast_pos (α:=ℝ) |>.mp ((exp_pos _).trans_le h₀)
  have h₁ : (M:ℝ) ≤ exp (3*E+3*b+4) := by
    have hlt : (M:ℝ) < exp (3*E+3*b+3) + 1 := by
      rw [hMdef]
      exact Nat.ceil_lt_add_one (exp_pos _).le
    have e1 : exp (3*E+3*b+4) = exp (3*E+3*b+3) * exp 1 := by
      rw [← exp_add]
      congr 1
      ring
    have e2 : (2:ℝ) ≤ exp 1 := by linarith only [add_one_le_exp (1:ℝ)]
    have e3 : (1:ℝ) ≤ exp (3*E+3*b+3) := one_le_exp (by positivity)
    have e4 : exp (3*E+3*b+3) * 2 ≤ exp (3*E+3*b+3) * exp 1 :=
      mul_le_mul_of_nonneg_left e2 (exp_pos _).le
    rw [e1]
    linarith only [hlt,e3,e4]
  have h₂ : (M:ℝ) ≤ exp (b'^5) := by
    refine h₁.trans (exp_le_exp.mpr ?_)
    linarith only [hs,hE,hb]
  have hcount : ((Fejer.rows (points M k)).card : ℝ) ≤ exp (14*D₀*E) := by
    apply le_trans (Nat.cast_le.mpr (show (Fejer.rows (points M k)).card ≤
      ((points M k) ×ˢ (points M k)).card from card_image_le))
    rw [card_product,Fourier.size,Nat.cast_mul,Nat.cast_pow]
    have h7 : 3*E+3*b+4 ≤ 7*E := by linarith only [hE,hb]
    have hMk : (M:ℝ)^k ≤ exp (7*D₀*E) := by
      calc (M:ℝ)^k ≤ (exp (3*E+3*b+4))^k := pow_le_pow_left₀ (Nat.cast_nonneg _) h₁ k
        _ = exp (k * (3*E+3*b+4)) := (exp_nat_mul _ _).symm
        _ ≤ exp (7*D₀*E) := exp_le_exp.mpr (by
            calc (k:ℝ) * (3*E+3*b+4) ≤ D₀ * (7*E) :=
                  mul_le_mul hD h7 (by positivity) hD0
              _ = 7*D₀*E := by ring)
    calc (M:ℝ)^k * (M:ℝ)^k ≤ exp (7*D₀*E) * exp (7*D₀*E) :=
          mul_le_mul hMk hMk (by positivity) (exp_pos _).le
      _ = exp (14*D₀*E) := by
          rw [← exp_add]
          congr 1
          ring
  refine ⟨Fejer.rows (points M k),fun u x => (weight (points M k) u:ℂ)*coef F u x,
    fun u hu => weighted (data_mono h hb') (fun i => (rows_bound hu i).trans h₂)
      (by unfold weight; positivity) (weight_le _ _),hcount,?_⟩
  intro x z
  exact (uniform hp h (exp_pos _) x z).trans (sharp_scales h.central h₀)

/-- `flat_trig` with the number of terms counted through a bound `D₀` for the
number of variables. -/
theorem flat_trig_dim {φ : Vec d → ℝ} (hcap : ∀ z, |φ z| ≤ 1)
    (hper : ∀ z (p : Pt d), φ (z + asReal p) = φ z) {Λ B : ℝ}
    (hφ : ∀ z w r, 0 ≤ r → Bounded (z - w) r → |φ z - φ w| ≤ Λ * r)
    (hB : 100 ≤ B) (hd : (d:ℝ) ≤ B) (hΛ : Λ ≤ 2 * exp B) (hE : B ≤ E)
    (hD : (d:ℝ) ≤ D₀) :
    ∃ (rws : Finset (Pt d)) (c : Pt d → ℂ), (∀ u ∈ rws, ‖c u‖ ≤ 1) ∧
      (rws.card : ℝ) ≤ exp (14*D₀*E) ∧
      ∀ z, ‖((φ z : ℝ) : ℂ) - (∑ u ∈ rws, 2 * c u * wave (rowValue u z) - 1)‖ ≤
        2 * exp (-E) := by
  have hE100 : (100:ℝ) ≤ E := hB.trans hE
  have hE0 : 0 ≤ E := by linarith only [hE100]
  have hs : 7*E ≤ E^5 := by
    have h4 : (100:ℝ)^4 ≤ E^4 := pow_le_pow_left₀ (by norm_num) hE100 4
    have h7 : (7:ℝ) ≤ E^4 := le_trans (by norm_num) h4
    calc 7*E ≤ E^4 * E := mul_le_mul_of_nonneg_right h7 hE0
      _ = E^5 := by ring
  obtain ⟨rws,T,hmode,hcount,happ⟩ := sharp_expansion_dim (F := flatTest φ hcap hper) hB
    (flat_data hcap hper hφ (le_trans (by norm_num) hB) hd hΛ) hE hE hs hD
  refine ⟨rws,fun u => T u 0,fun u hu => (hmode u hu).cap 0,hcount,fun z => ?_⟩
  have h1 : ‖(((1 + φ z) / 2 : ℝ) : ℂ) - ∑ u ∈ rws, T u 0 * wave (rowValue u z)‖ ≤
      exp (-E) := happ 0 z
  have e2 : ∑ u ∈ rws, 2 * T u 0 * wave (rowValue u z) =
      2 * ∑ u ∈ rws, T u 0 * wave (rowValue u z) := by
    rw [mul_sum]
    exact sum_congr rfl fun u _ => by ring
  have e : ((φ z : ℝ) : ℂ) - (∑ u ∈ rws, 2 * T u 0 * wave (rowValue u z) - 1) =
      2 * ((((1 + φ z) / 2 : ℝ) : ℂ) - ∑ u ∈ rws, T u 0 * wave (rowValue u z)) := by
    rw [e2]
    push_cast
    ring
  rw [e,norm_mul]
  have h2 : ‖(2:ℂ)‖ = 2 := by norm_num
  rw [h2]
  exact mul_le_mul_of_nonneg_left h1 (by norm_num)

end DX

end FourTerm
