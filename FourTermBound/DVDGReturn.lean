module

public import FourTermBound.DVDGMeanError
public import FourTermBound.DVDGScale
public import FourTermBound.DVDGWindowLaw

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DI.Sample
namespace DG
variable {n m p d N D k u l : ℕ} {I J : Box} {b R : ℝ}


variable {z w y : Pair} {s : Finset Pair}

variable {U : Fin I.n → ℕ} {i : Fin I.n} {x x' : Pt I.n}

variable {V : Progressions J.n} {f : Pt I.n → ℂ} {A B : Axes J.n}

theorem mean_square (hr : Ranges I J N U b) (hv : DI.Slice (b^9300) J V)
    (h : A.Separate B) (hf : BoundedInput I f) :
    (rule I J.n U).apply (A.error B V I (rest I f (cutoff b))) ≤ (exp (-(b^10000)))^2 := by
  have hp : 1 ≤ b := by linarith only [hr.large]
  have h₁ := A.spread_window hr hv
    (show 100*b^9300 ≤ first b from factor hr.large (by decide))
    ((show first b ≤ b^200000 from pow_le_pow_right₀ hp (by decide)).trans hr.length)
  have h₂ := B.spread_window hr hv
    (show 100*b^9300 ≤ nextLevel b from factor hr.large (by decide))
    ((show nextLevel b ≤ b^200000 from pow_le_pow_right₀ hp (by decide)).trans hr.length)
  have hc : 0 ≤ cutoff b := (exp_pos _).le
  exact (A.mean_error B V h h₁ h₂ hc (exp_pos _).le (rest_flat I f hc) (rest_cap hf _)
    (exp_pos _).le (tolerance hr.large)).trans (margin hr.large hr.dim_bound)

lemma root_mean (I : Box) (m : ℕ) (U : Fin I.n → ℕ)
    (e : DI.Sample.Path I.n m → ℝ) (he : ∀ P, 0 ≤ e P)
    (h : (rule I m U).apply e ≤ (exp (-R))^2) :
    (rule I m U).apply (fun P => √(e P)) ≤ exp (-R) := by
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (exp_pos _).le
  apply le_trans _ h
  rw [path_avg,path_avg]
  apply (second ⟨_,stopped m U⟩ _).trans
  apply avg.mono
  intro W _
  apply (second I.present _).trans
  exact le_of_eq (avg.congr fun _ _ => Real.sq_sqrt (he _))

theorem sampled (hr : Ranges I J N U b) (hv : DI.Slice (b^9300) J V)
    (h : A.Separate B) (hf : BoundedInput I f) :
    (truncation I f (cutoff b)).Tracks (rule I J.n U) V f (b^10000) :=
  ⟨_,fun _ hP => Axes.residual_bound h hr hv hf _ hP,
    root_mean I _ U _ (A.error_nn B V I _) (mean_square hr hv h hf)⟩

lemma four (hd : m = 32) : ∃ A B : Axes m, A.Separate B := by
  subst m
  exact ⟨⟨0,1,by decide⟩,⟨2,3,by decide⟩,by unfold Axes.Separate; decide⟩

/-- Linear case of DGsample on the actual DH sampler. -/
theorem linear (D : ℕ) : Linear D := by
  intro I J N U b _ _ hr V hv f hf
  obtain ⟨A,B,h⟩ := four hr.dim
  exact ⟨truncation I f (cutoff b),truncation_cap hf (exp_pos _) (truncation_size hr.large),
    sampled hr hv h hf⟩

end DG
end FourTerm
