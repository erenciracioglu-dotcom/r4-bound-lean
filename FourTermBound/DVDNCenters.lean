module

public import FourTermBound.DVDNIntegrated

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
open MeasureTheory
namespace Densities
variable (F : Densities p w U) (call : Call p C δ w t I f U)

lemma raw_distance {g : Pt I.n → ℝ}
    (hg : ∀ x ∈ I.sites, 0 ≤ g x ∧ g x ≤ 1) :
    |F.raw call g - F.reference.baseMean call g| ≤ tol p := by
  let k (x : Pt I.n) := if x ∈ I.sites then g x else 0
  have hk (x : Pt I.n) : |k x| ≤ 1 := by
    unfold k
    split
    next h => rw [abs_of_nonneg (hg x h).1]; exact (hg x h).2
    norm_num
  have he (u : Inputs F.reference) (hu : u ∈ (F.reference.prior call).nodes) :
      avg F.reference.box.sites (k ∘ F.reference.place u) =
      avg F.reference.box.sites (g ∘ F.reference.place u) := by
    obtain ⟨h₁,h₂⟩ := (F.reference.supported call _).mp hu
    let R : Spatial F.reference := ⟨u.1,u.2,h₁,h₂⟩
    apply avg.congr
    intro z hz
    exact ite_eq_left (R.into hz)
  have h₁ : F.raw call k = F.raw call g :=
    (F.reference.prior call).congr fun u hu => congrArg (· * _) (he u hu)
  have h₂ : F.reference.baseMean call k = F.reference.baseMean call g :=
    (F.reference.prior call).congr he
  rw [← h₁,← h₂]
  simpa only [raw,tol,one_mul] using F.reference.prior_mean call (by decide)
    (LiftLaw.free_cover call) F.regular F.mass F.constant k hk

lemma eval_cap {g : Pt I.n → ℝ}
    (hg : ∀ x ∈ I.sites, 0 ≤ g x ∧ g x ≤ 1) (y : Center U) :
    |(F.family call).eval g y| ≤ 1 := by
  have hm (L : Drawn (F.atlas y)) : 0 ≤ mean g L ∧ mean g L ≤ 1 :=
    ⟨avg.nonneg fun _ hz => (hg _ (L.R.into hz)).1,
      avg.bound (F.atlas y).box.present fun _ hz => (hg _ (L.R.into hz)).2⟩
  change |((F.lift y).law call).apply (mean g)| ≤ 1
  rw [abs_of_nonneg (((F.lift y).law call).nonneg fun L _ => (hm L).1)]
  exact ((F.lift y).law call).cap zero_le_one fun L _ => (hm L).2

theorem compares : (F.family call).Compares call := by
  intro g hg
  let _ := F.prob
  obtain ⟨hi,he⟩ := (F.weighted_mean call g).ratio_mean (F.mass_integrable call)
    (fun y => (F.lift y).normalizer_pos call) (fun y => (F.lift y).normalization call)
    (F.eval_cap call hg)
  refine ⟨hi,?_⟩
  apply (abs_sub_le _ (F.raw call g) _).trans
  apply (add_le_add he (F.raw_distance call hg)).trans
  apply le_trans _ (exp_monotone (neg_le_neg
    (pow_le_pow_right₀ (by linarith only [call.high_P] : 1 ≤ P p) (by decide : 6 ≤ 7))))
  linarith only [tol_cost call,show 0 ≤ tol p from (exp_pos _).le]

theorem works (y : Center U) (hm : (F.lift y).Mixed call)
    (hr : Returns ((F.lift y).law call)) : (F.family call).Works call y :=
  ⟨(F.lift y).law_full call,(F.lift y).located call,(F.lift y).dominated call,
    (F.lift y).compare call hm,hr⟩

end Densities
end DN
end FourTerm
