module

public import FourTermBound.DVAdjusted
public import FourTermBound.DVTruncated

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


open Grid Smoothing
attribute [local irreducible] B P T
namespace DT
variable {p d m k C : ℕ} {w t δ : ℝ} {I : Box} {U : Fiber I d} {S : Setup p w U m k}

/-- Original modular parameters of the forecast. M can be arbitrarily large. -/
structure Modular (O : Outputs S) where
  D : DQ.System I.n S.s S.n O.a m k
  step : D.h = S.V.step
  labels : D.m+(S.n+S.s) = vars p I.n O.a (S.n+S.s)
  good : D.Good (rank p)
  q : ℕ
  pos : 0 < q
  depth : q^2 ∣ D.M

/-- Fixed real auxiliary variables after DT (4). -/
structure Label (O : Outputs S) where
  z : Vec O.a
  R : Ramp I.n (B p)
  det : ℝ
  det_cap : 0 ≤ det ∧ det ≤ exp (B p^13)
  left : Pt S.s → Joint I.n S.n m k
  middle : Pt S.s → Joint I.n S.n m k
  A : Fin k → Vec O.a

variable {O : Outputs S} {f : Pt I.n → ℝ}

lemma Modular.suitable (M : Modular O) (call : Call p C δ w t I f U)
    (hg : GroupSize C t m k) : DQ.Suitable M.D (B p) (rank p) := by
  have hh := O.dims
  have ha : O.a ≤ d := by omega
  have hR := (call.forecast.labels O.a _ _ _ ha S.inputs hg).1
  refine ⟨?_,hR,M.good⟩
  have hx := call.forecast.large
  have hv := call.forecast.base O.a _ ha S.inputs
  have hl : 0 ≤ log (1/t) := log_nonneg ((le_div_iff₀ call.target).mpr (by simpa using call.below))
  have h₂ : 0 < gap p := (exp_pos _).trans_le call.forecast.gapLo
  have h₃ : 0 ≤ log (1/gap p) := log_nonneg
    ((le_div_iff₀ h₂).mpr (by linarith only [call.forecast.gapHi]))
  have hs : log M.D.h ≤ B p := by
    rw [M.step]
    exact (log_le_iff_le_exp (by exact_mod_cast S.V.positive)).mpr S.big.step
  rw [← M.labels,Nat.cast_add] at hv
  linarith only [hv,hl,h₃,hs,S.data.horiz,S.data.central,(Nat.cast_le.mpr ha : (O.a:ℝ) ≤ d),
    power_step hx (by decide : 1 < 3),pow_one (B p),hx]

lemma Modular.truncated (M : Modular O) (call : Call p C δ w t I f U)
    (hg : GroupSize C t m k) (h : DQ.Representation C) : DQ.Truncated M.D (B p) :=
  (h _ _ _ _ _ _ _ _ _ call.forecast.large call.forecast.threshold (M.suitable call hg)).truncate
    call.forecast.large

end DT
end FourTerm
