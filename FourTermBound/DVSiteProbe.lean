module

public import FourTermBound.DVModLoadCap

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing
attribute [local irreducible] B P T rank
namespace DT
variable {p d m k C : ℕ} {w t δ : ℝ} {I : Box} {U : Fiber I d} {S : Setup p w U m k}
    {O : Outputs S} {M : Modular O} {f : Pt I.n → ℝ}

/-- A scalar integrand in DR (2), including both real densities but before
multiplication by the modular and actual label weights. -/
abbrev Probe (M : Modular O) := Pt I.n → Pt S.s → Pt S.n → Pt M.D.m → ℝ

def Outputs.site (O : Outputs S) (f : Pt I.n → ℝ) (i : Pt I.n) :=
  if S.active i ∧ O.omitted i then massFactor O.N * cutoff (S.localArg i) * f i else 0

def observe (M : Modular O) (f : Pt I.n → ℝ) (G : Probe M) (i : Pt I.n) (u : Pt S.s) (v : Pt S.n) :=
  S.costAt (O.site f) i u v * M.D.filterMean i (O.deck i) u v (G i u v)

def forecast (M : Modular O) (f : Pt I.n → ℝ) (G : Probe M) :=
  mean I.sites S.J S.V (observe M f G)

def Label.fiber (Y : Label O) (M : Modular O) : Probe M := fun i u v r =>
  Y.det * Y.R.val (normalized I i) *
    ((radius (B p))⁻¹^O.a * shape (radius (B p)) (O.real i - Y.z)) *
      Y.evalAt M i u v (M.D.horiz r u v) (M.D.central r u v)

lemma Label.observe_eq (Y : Label O) (M : Modular O) (f : Pt I.n → ℝ)
    (i : Pt I.n) (u : Pt S.s) (v : Pt S.n) :
    observe M f (Y.fiber M) i u v = Y.full M f i u v := by
  rw [observe,Label.full,Setup.costAt,Setup.costAt,Outputs.site,Label.factor]
  split
  · rw [Label.density,DQ.System.conditional,DQ.System.filterMean]
    simp only [Label.fiber,Label.scale,mul_assoc]
    simp_rw [← avg.mul]
    apply avg.congr
    intro r _
    split <;> ring
  · simp

lemma Label.forecast_eq (Y : Label O) (M : Modular O) (f : Pt I.n → ℝ) :
    forecast M f (Y.fiber M) = Y.value M f :=
  mean.congr _ _ _ fun i _ u _ v _ => Y.observe_eq M f i u v

lemma Outputs.site_abs (O : Outputs S) {i : Pt I.n} (hf : |f i| ≤ 1) (hd : (d:ℝ) ≤ B p) :
    |O.site f i| ≤ exp (10*B p^2) := by
  rw [Outputs.site]
  split
  · rw [abs_mul,abs_mul,abs_of_nonneg (cutoff_cap _).1,
      abs_of_pos (factor_pos (fun j => (O.small j).1))]
    apply (mul_le_of_le_one_right (mul_nonneg (factor_pos (fun j => (O.small j).1)).le
      (cutoff_cap _).1) hf).trans
    exact (mul_le_of_le_one_right (factor_pos (fun j => (O.small j).1)).le
      (cutoff_cap _).2).trans ((O.mass_price hd).trans_eq (by congr 1; ring))
  · rw [abs_zero]
    exact (exp_pos _).le

end DT
end FourTerm
