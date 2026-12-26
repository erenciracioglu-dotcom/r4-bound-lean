module

public import FourTermBound.DVSiteProbe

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

variable {α : Type}

def blend (M : Modular O) (Q : Rule α) (G : α → Probe M) : Probe M :=
  fun i u v r => Q.apply fun z => G z i u v r

theorem observe_blend (M : Modular O) (f : Pt I.n → ℝ) (Q : Rule α) (G : α → Probe M)
    (i : Pt I.n) (u : Pt S.s) (v : Pt S.n) :
    observe M f (blend M Q G) i u v = Q.apply (fun z => observe M f (G z) i u v) := by
  simp only [observe,DQ.System.filterMean,Rule.mul]
  congr 1
  congr 1
  rw [Rule.avg_comm Q M.D.inputs.support (fun r z =>
    if Matches M.D.M (M.D.site r u v) i ∧ Matches M.D.M (M.D.output r u v) (O.deck i)
    then G z i u v r else 0)]
  apply avg.congr
  intro r _
  split
  · rfl
  · simp [Rule.apply]

theorem forecast_rule (M : Modular O) (f : Pt I.n → ℝ) (Q : Rule α) (Y : α → Label O) :
    forecast M f (blend M Q (fun z => (Y z).fiber M)) =
      Q.apply (fun z => (Y z).value M f) := by
  simp_rw [← Label.forecast_eq,forecast]
  rw [mean.rule I.sites S.J S.V Q (fun z => observe M f ((Y z).fiber M))]
  exact mean.congr _ _ _ fun i _ u _ v _ =>
    observe_blend M f Q (fun z => (Y z).fiber M) i u v

def Close (M : Modular O) (G H : Probe M) (E : Pt I.n → ℝ) :=
  ∀ i ∈ I.sites, S.active i → O.omitted i → ∀ u ∈ S.J.support, ∀ v ∈ S.V.support,
    ∀ r ∈ M.D.inputs.support, cutoff (S.localArg i) * |G i u v r - H i u v r| ≤ E i

lemma scale_filter (M : Modular O) (i : Pt I.n) (u : Pt S.s) (v : Pt S.n)
    (G : Pt M.D.m → ℝ) (a : ℝ) :
    M.D.filterMean i (O.deck i) u v (fun r => a * G r) =
      a * M.D.filterMean i (O.deck i) u v G := by
  rw [DQ.System.filterMean,DQ.System.filterMean,mul_left_comm a]
  congr 1
  rw [← avg.mul]
  apply avg.congr
  intro r _
  split <;> simp

def loadPrice (x : ℝ) := exp (10*x^2) * exp (x^12)

theorem observe_close (ha : DQ.Suitable M.D (B p) (rank p))
    (hx : 100 ≤ B p) (hd : (d:ℝ) ≤ B p) (hf : ∀ i ∈ I.sites, |f i| ≤ 1)
    {G H : Probe M} {E : Pt I.n → ℝ} (he : ∀ i ∈ I.sites, 0 ≤ E i) (hc : Close M G H E)
    (i : Pt I.n) (hi : i ∈ I.sites) (u : Pt S.s) (hu : u ∈ S.J.support)
    (v : Pt S.n) (hv : v ∈ S.V.support) :
    |observe M f G i u v - observe M f H i u v| ≤ loadPrice (B p) * S.costAt E i u v := by
  rw [observe,observe,← mul_sub,abs_mul,Setup.costAt,Setup.costAt,abs_mul,
    abs_of_nonneg (S.weight_nonneg i u v)]
  by_cases h : S.active i ∧ O.omitted i
  · have ht := M.D.filter_close ha hx i (O.deck i) u v (G := fun r =>
      cutoff (S.localArg i) * G i u v r) (H := fun r => cutoff (S.localArg i) * H i u v r)
      (he _ hi) (fun r hr => by
        rw [← mul_sub,abs_mul,abs_of_nonneg (cutoff_cap _).1]
        exact hc i hi h.1 h.2 u hu v hv r hr)
    rw [scale_filter,scale_filter,← mul_sub,abs_mul,abs_of_nonneg (cutoff_cap _).1] at ht
    have hs : |massFactor O.N * f i| ≤ exp (10*B p^2) := by
      rw [abs_mul,abs_of_pos (factor_pos (fun j => (O.small j).1))]
      exact (mul_le_of_le_one_right (factor_pos (fun j => (O.small j).1)).le
        (hf i hi)).trans ((O.mass_price hd).trans_eq (by congr 1; ring))
    rw [Outputs.site,ite_eq_left h,mul_right_comm (massFactor O.N),abs_mul,
      abs_of_nonneg (cutoff_cap _).1]
    apply le_trans _ (le_trans (mul_le_mul (mul_le_mul_of_nonneg_right hs
      (S.weight_nonneg i u v)) ht (mul_nonneg (cutoff_cap _).1 (abs_nonneg _))
      (mul_nonneg (exp_pos _).le (S.weight_nonneg i u v))) (le_of_eq (by unfold loadPrice; ring)))
    exact le_of_eq (by ring)
  · rw [Outputs.site,ite_eq_right h,abs_zero,zero_mul,zero_mul]
    exact mul_nonneg (by unfold loadPrice; positivity) (mul_nonneg (he _ hi) (S.weight_nonneg _ _ _))

end DT
end FourTerm
