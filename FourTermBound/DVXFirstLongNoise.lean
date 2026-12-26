module

public import FourTermBound.DVXFirstLong

@[expose] public section

/-!
# The noise width at the first long variable

Written by Claude (step C7 for `SampleContacts`, the facts of the chart,
fourth piece). Two more conditions of `window_contacts` for the first long
variable of the chart, whose noise width is `jitter (tau (B p)) I.n`, that is
`exp (-(B p^10)) / (1000 * (I.n + 32))`:

* `firstLong_noise`: the half width is at least `exp (-(B p^10 + B p))`
  (the condition `hν`, with `ν := B p^10 + B p`);
* `firstLong_room`: the length `N` of a window in that direction is at most
  the whole part of half width over pitch, for every site variable (the
  condition `hu`). It uses that the box of the call has sides of at least
  `exp (K p^10)`, and that `2 * P p + B p^10 + B p ≤ K p^10`.
-/

noncomputable section

namespace FourTerm

open Real Finset
open scoped Classical

set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DX

open DN DN.LiftLaw DP DT Cubes Cubes.Count DH

variable {p d C : ℕ} {w t δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}
variable {A : Chart p w U}

/-- A thousand times the number of site variables plus `32` is at most
`exp (B p)`. -/
lemma noise_count (A : Chart p w U) (call : Call p C δ w t I f U) :
    1000*((I.n:ℝ)+32) ≤ exp (B p) := by
  have hb : 100 ≤ B p := A.big
  have hn : (I.n:ℝ) ≤ B p :=
    (Nat.cast_le.mpr (site_le_total A)).trans (A.parameters.dim call)
  have h20 : (1048576:ℝ) ≤ exp 20 := by
    have h := two_pow_le_exp 20
    norm_num at h
    exact h
  have h1 : B p - 19 ≤ exp (B p - 20) := by
    have h := add_one_le_exp (B p - 20)
    linarith only [h]
  have e : exp (B p) = exp (B p - 20) * exp 20 := by
    rw [← exp_add]
    congr 1
    ring
  have h2 : (B p - 19) * 1048576 ≤ exp (B p - 20) * exp 20 :=
    mul_le_mul h1 h20 (by norm_num) (exp_pos _).le
  rw [e]
  linarith only [h2,hn,hb]

/-- The condition `hν` of `window_contacts` at the first long variable. -/
lemma firstLong_noise (A : Chart p w U) (call : Call p C δ w t I f U) :
    exp (-(B p^10 + B p)) ≤ A.half false (some (firstLong A)) := by
  show exp (-(B p^10 + B p)) ≤ A.noiseWidth (firstLong A)
  unfold Chart.noiseWidth
  rw [ite_eq_left (firstLong_val A)]
  unfold jitter tau
  have hpos : (0:ℝ) < 1000*((I.n:ℝ)+32) := by positivity
  rw [le_div_iff₀ hpos]
  have hc := noise_count A call
  have e : exp (-(B p^10 + B p)) = exp (-(B p^10)) * exp (-(B p)) := by
    rw [← exp_add]
    congr 1
    ring
  have h1 : exp (-(B p)) * (1000*((I.n:ℝ)+32)) ≤ 1 := by
    calc exp (-(B p)) * (1000*((I.n:ℝ)+32)) ≤ exp (-(B p)) * exp (B p) :=
          mul_le_mul_of_nonneg_left hc (exp_pos _).le
      _ = 1 := by rw [← exp_add,neg_add_cancel,exp_zero]
  rw [e,mul_assoc]
  exact mul_le_of_le_one_right (exp_pos _).le h1

/-- The condition `hu` of `window_contacts` at the first long variable. -/
lemma firstLong_room (call : Call p C δ w t I f U) (Z : Window A) (l : Fin I.n) :
    Z.V.len (firstLong A) ≤
      ⌊A.half false (some (firstLong A)) / A.pitch l (some (firstLong A))⌋₊ := by
  apply Nat.le_floor
  show (Z.V.len (firstLong A) : ℝ) ≤
    A.half false (some (firstLong A)) / ((A.sides (firstLong A) : ℝ) / (I.H l : ℝ))
  rw [firstLong_side A]
  have hJ := firstLong_noise A call
  have hT : 0 < (T p:ℝ) := time_pos p
  have hH : 0 < (I.H l : ℝ) := Nat.cast_pos.mpr (I.pos l)
  have hq : 0 < (T p:ℝ) / (I.H l : ℝ) := div_pos hT hH
  have hNT : (Z.V.len (firstLong A) : ℝ) ≤ (T p:ℝ) := Nat.cast_le.mpr (firstLong_len_le Z)
  have hTP : (T p:ℝ) = exp (P p) := by
    rw [P,Real.exp_log hT]
  have hHK : exp (K p^10) ≤ (I.H l : ℝ) := (Real.le_log_iff_exp_le hH).mp (call.long l)
  have hP : 1000 ≤ P p := call.high_P
  have hP1 : P p ≤ P p^1000 := le_self_pow₀ (by linarith only [hP]) (by decide)
  have hPK : P p ≤ K p := hP1.trans call.late.rank
  have hb : 100 ≤ B p := A.big
  have hB1 : B p ≤ B p^10 := le_self_pow₀ (by linarith only [hb]) (by decide)
  have hBK : B p^10 ≤ K p := call.late.dm
  have hK1 : 1 ≤ K p := by linarith only [hPK,hP]
  have hK2 : K p^2 ≤ K p^10 := pow_le_pow_right₀ hK1 (by decide)
  have hK4 : 4 * K p ≤ K p^2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by linarith only [hPK,hP]) (by linarith only [hK1])
  rw [le_div_iff₀ hq]
  calc (Z.V.len (firstLong A) : ℝ) * ((T p:ℝ) / (I.H l : ℝ))
      ≤ (T p:ℝ) * ((T p:ℝ) / (I.H l : ℝ)) := mul_le_mul_of_nonneg_right hNT hq.le
    _ = (T p:ℝ) * (T p:ℝ) / (I.H l : ℝ) := by ring
    _ ≤ exp (-(B p^10 + B p)) := by
        rw [div_le_iff₀ hH]
        calc (T p:ℝ) * (T p:ℝ) = exp (P p) * exp (P p) := by rw [hTP]
          _ = exp (P p + P p) := (exp_add _ _).symm
          _ ≤ exp (-(B p^10 + B p) + K p^10) :=
              exp_monotone (by linarith only [hPK,hB1,hBK,hK2,hK4])
          _ = exp (-(B p^10 + B p)) * exp (K p^10) := exp_add _ _
          _ ≤ exp (-(B p^10 + B p)) * (I.H l : ℝ) :=
              mul_le_mul_of_nonneg_left hHK (exp_pos _).le
    _ ≤ A.half false (some (firstLong A)) := hJ

end DX
end FourTerm
