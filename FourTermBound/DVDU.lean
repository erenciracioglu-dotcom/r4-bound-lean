module

public import FourTermBound.DVSpatial
public import FourTermBound.DVPrep

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
attribute [local irreducible] K E B P

def normalized (I : Box) (x : Pt I.n) : Vec I.n :=
  fun i => (x i:ℝ)/I.H i

def chartPolys {I T : Box} {d : ℕ} (U : Fiber I d) (j : Cut T I) (center : Vec d) :
    Fin d → Quad T.n := fun i => ((U.C i).pull j).minus (center i)

/-- Data of DU (6), including the spatial argument of the real mask.
The center here is that of the sampler. It need not equal the original DK offset. -/
def Localized (p : ℕ) (w g : ℝ) (I : Box) (f : Pt I.n → ℝ) {d : ℕ} (U : Fiber I d)
    (d₀ k₀ u : ℕ) : Prop :=
  ∃ (T : Box) (j : Cut T I) (center : Vec d) (y₀ : Vec I.n) (Z : Fin k₀ → Quad T.n)
    (W : Local.Spatial I.n d k₀) (m : ℕ) (t : Pt d),
    0 < T.n ∧ T.n ≤ I.n + d₀ + k₀*u ∧ I.volume - P p ^ 30 ≤ T.volume ∧
    0 < m ∧ log m ≤ residueCost (B p) ∧
    Local.SpatialRegular W (localLip (B p)) ∧
    (∀ q ∈ T.sites, ∀ i, |normalized I (j.atPt q) i - y₀ i| ≤ localRadius (B p)) ∧
    Local.SpatialScore T (f ∘ j.atPt) g (chartPolys U j center) Z W
      (normalized I ∘ j.atPt) m t (chartWidth (B p) w) (2*localMargin (B p))

def ToChart (C : ℕ) (c δ : ℝ) : Prop :=
  ∀ (p : ℕ) (w t : ℝ) (I : Box) (f : Pt I.n → ℝ) (d : ℕ) (U : Fiber I d),
    Call p C δ w t I f U →
    ∃ d₀ k₀ u : ℕ, GroupSize C t d₀ k₀ ∧ u ≤ d*(2*pairs p+1) ∧
      Localized p w ((1+c)*t) I f U d₀ k₀ u

variable {p C d : ℕ} {w t c δ : ℝ} {I : Box} {f : Pt I.n → ℝ} {U : Fiber I d}

lemma Call.capacity (h : Call p C δ w t I f U) : (d:ℝ) ≤ B p := by
  have h₀ := h.forecast.base 0 0 (Nat.zero_le _) (Nat.zero_le _)
  have h₁ : 0 ≤ log (1/t) := log_nonneg ((le_div_iff₀ h.target).mpr (by simpa using h.below))
  have h₂ : 0 < gap p := (exp_pos _).trans_le h.forecast.gapLo
  have h₃ : 0 ≤ log (1/gap p) := log_nonneg
    ((le_div_iff₀ h₂).mpr (by linarith only [h.forecast.gapHi]))
  linarith only [h₀,h₁,h₃,Nat.cast_nonneg (α:=ℝ) I.n,Nat.cast_nonneg (α:=ℝ) (vars p I.n 0 0)]

lemma Call.parameter_pos (h : Call p C δ w t I f U) : 0 < p := by
  by_contra! he
  have hp : p = 0 := by omega
  have ha := h.forecast.large
  rw [B,hp,Nat.cast_zero,zero_pow (by decide : (10^14:ℕ) ≠ 0)] at ha
  norm_num at ha

theorem local_to_prepared (hc : 0 < c) (forward : ToChart C c δ) : PreparedGain C c δ := by
  intro p w t I f d U call
  obtain ⟨d₀,k₀,u,hg,hu,T,j,b,y₀,Z,W,m,r,hd,hn,hcost,hm,hsize,hW,hclose,hs⟩ :=
    forward _ _ _ _ _ _ _ call
  have hb := call.forecast.large
  have hf := (j.sparse call.sparse).bounds
  have ht : 0 < (1+c)*t := mul_pos (by positivity) call.target
  have ht' := hs.below hW (fun q hq => (hf q hq).2) (by unfold localMargin; positivity)
  have hw := chart_bounds hb call.width
  have hv := hw.2.trans (call.narrow.trans (by norm_num : (1:ℝ)/100 ≤ 1/4))
  have hh := hs.freeze hW hb hf ht.le y₀ hclose
  obtain ⟨A,w',hlo,hhi,hout⟩ := hh.ordinary (pow_pos call.parameter_pos 20)
    hf ⟨ht.le,ht'.le⟩ (hW.regular y₀) (exp_pos _).le hm hw.1 hv
    (exp_pos _ ) (radius_small hb) (local_error hb call.capacity)
  refine ⟨d₀,k₀,u,hg,hu,T,j,A,w',hd,hn,hcost,(final_lower hb call.width hm hsize).trans hlo,
    hhi.trans (final_upper hb call.width hm),?_⟩
  simpa only [discount,Nat.cast_pow,gap] using hout

theorem chart_conditional (hc : 0 < c) (hc' : c ≤ 1/4) (hδ : 0 < δ) (hδ' : δ ≤ 1/2)
    (dk : Preparation C) (forward : ToChart C c δ) : Claim :=
  prepared_conditional hc hc' hδ hδ' dk (local_to_prepared hc forward)

end FourTerm
