module

public import FourTermBound.DVFejer

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DX
open Grid Fourier Integral DJ Fejer
open scoped ComplexConjugate

variable {d k : ℕ} {F : Test d k} {b b' E : ℝ}

/-- A data bound can be enlarged. -/
lemma data_mono (h : Data F b) (hb : b ≤ b') : Data F b' where
  large := h.large.trans hb
  horiz := h.horiz.trans hb
  central := h.central.trans hb
  coeff := fun i j l => (h.coeff i j l).trans (exp_le_exp.mpr hb)
  lip := fun x y z w r hr hx hy hz hw hd he =>
    (h.lip x y z w r hr hx hy hz hw hd he).trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hb) hr)

/-- The two errors of the vertical Fejer expansion at smoothing radius
`exp (-(E+b+1))` and grid size at least `exp (3E+3b+3)` add up to at most
`exp (-E)`. -/
lemma sharp_scales {M : ℕ} (hk : (k:ℝ) ≤ b) (hM : exp (3*E+3*b+3) ≤ M) :
    exp b * exp (-(E+b+1)) + 1/(exp (-(E+b+1)))^2 * ((k:ℝ)/M) ≤ exp (-E) := by
  have hM0 : (0:ℝ) < M := (exp_pos _).trans_le hM
  have h1 : exp b * exp (-(E+b+1)) = exp (-E) * exp (-1) := by
    rw [← exp_add,← exp_add]
    congr 1
    ring
  have h2 : 1/(exp (-(E+b+1)))^2 = exp (2*E+2*b+2) := by
    rw [← exp_nat_mul,one_div,← exp_neg]
    congr 1
    push_cast
    ring
  have e2 : (2:ℝ) ≤ exp 1 := by linarith only [add_one_le_exp (1:ℝ)]
  have he1 : exp (-1) ≤ 1/2 := by
    rw [exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) e2
  have hk2 : 2 * (k:ℝ) ≤ exp (b+1) := by
    have e3 : b ≤ exp b := by linarith only [add_one_le_exp b]
    calc 2 * (k:ℝ) ≤ 2 * b := by linarith only [hk]
      _ ≤ 2 * exp b := by linarith only [e3]
      _ ≤ exp 1 * exp b := mul_le_mul_of_nonneg_right e2 (exp_pos b).le
      _ = exp (b+1) := by
          rw [← exp_add]
          congr 1
          ring
  have e5 : exp (2*E+2*b+2) * exp (b+1) = exp (-E) * exp (3*E+3*b+3) := by
    rw [← exp_add,← exp_add]
    congr 1
    ring
  have h3 : exp (2*E+2*b+2) * ((k:ℝ)/M) ≤ exp (-E) / 2 := by
    rw [mul_div_assoc',div_le_iff₀ hM0]
    calc exp (2*E+2*b+2) * (k:ℝ) = exp (2*E+2*b+2) * (2 * (k:ℝ)) / 2 := by ring
      _ ≤ exp (2*E+2*b+2) * exp (b+1) / 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk2 (exp_pos _).le)
            (by norm_num)
      _ = exp (-E) / 2 * exp (3*E+3*b+3) := by
          rw [e5]
          ring
      _ ≤ exp (-E) / 2 * M := mul_le_mul_of_nonneg_left hM (by positivity)
  rw [h1,h2]
  have h4 := mul_le_mul_of_nonneg_left he1 (exp_pos (-E)).le
  linarith only [h3,h4]

/-- The vertical expansion of a test with a chosen error: a test with data
bound `b` is, uniformly within `exp (-E)`, a sum of at most `exp (14 b E)`
vertical modes. The packaged expansion of the earlier file gives the error
`exp (-(b^4))` with `exp (b^6)` rows only. -/
theorem sharp_expansion (hb : 100 ≤ b) (h : Data F b) (hE : b ≤ E) (hb' : b ≤ b')
    (hs : 7*E ≤ b'^5) :
    ∃ (rows : Finset (Pt k)) (T : Pt k → Vec d → ℂ),
      (∀ u ∈ rows, Mode F b' u (T u)) ∧ (rows.card : ℝ) ≤ exp (14*b*E) ∧
      ∀ x z, ‖(F.F x z:ℂ) - ∑ u ∈ rows, T u x * wave (rowValue u z)‖ ≤ exp (-E) := by
  have hb0 : 0 ≤ b := by linarith only [hb]
  have hE0 : 0 ≤ E := by linarith only [hE,hb]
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
  have hcount : ((Fejer.rows (points M k)).card : ℝ) ≤ exp (14*b*E) := by
    apply le_trans (Nat.cast_le.mpr (show (Fejer.rows (points M k)).card ≤
      ((points M k) ×ˢ (points M k)).card from card_image_le))
    rw [card_product,Fourier.size,Nat.cast_mul,Nat.cast_pow]
    have h7 : 3*E+3*b+4 ≤ 7*E := by linarith only [hE,hb]
    have hMk : (M:ℝ)^k ≤ exp (7*b*E) := by
      calc (M:ℝ)^k ≤ (exp (3*E+3*b+4))^k := pow_le_pow_left₀ (Nat.cast_nonneg _) h₁ k
        _ = exp (k * (3*E+3*b+4)) := (exp_nat_mul _ _).symm
        _ ≤ exp (7*b*E) := exp_le_exp.mpr (by
            calc (k:ℝ) * (3*E+3*b+4) ≤ b * (7*E) :=
                  mul_le_mul h.central h7 (by positivity) hb0
              _ = 7*b*E := by ring)
    calc (M:ℝ)^k * (M:ℝ)^k ≤ exp (7*b*E) * exp (7*b*E) :=
          mul_le_mul hMk hMk (by positivity) (exp_pos _).le
      _ = exp (14*b*E) := by
          rw [← exp_add]
          congr 1
          ring
  refine ⟨Fejer.rows (points M k),fun u x => (weight (points M k) u:ℂ)*coef F u x,
    fun u hu => weighted (data_mono h hb') (fun i => (rows_bound hu i).trans h₂)
      (by unfold weight; positivity) (weight_le _ _),hcount,?_⟩
  intro x z
  exact (uniform hp h (exp_pos _) x z).trans (sharp_scales h.central h₀)

end DX
end FourTerm
