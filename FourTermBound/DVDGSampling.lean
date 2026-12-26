module

public import FourTermBound.DVDGTrackProbe
public import FourTermBound.DVDGSimpleMode

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DI.Sample
namespace DG
variable {I J : Box} {n m d k D N : ℕ} {b L r ε δ η : ℝ} {U : Fin I.n → ℕ}
  {P : DI.Sample.Path n J.n} {w : Pt n → ℝ} {F : Test d k}
  {a : Pt J.n → ℂ} {R : Rule (DI.Sample.Path n J.n)}


variable {W H : Padded I → ℝ} {Q : QuadSeries I.n}
attribute [local irreducible] npowRec

variable {E : Padded I → ℂ} {V : DI.Sample.Path I.n J.n} {v : Pt I.n → ℝ}
  {e : DI.Sample.Path I.n J.n → ℝ} {T : Vec d → ℂ} {u : Pt k}

theorem Approx.tracks (h : Approx I b (v ∘ unpad I) Q H E) (hr : Ranges I J N U b)
    (hf : Data F b) (B : DJ.Expansion F (b^2)) :
    Q.Tracks J (rule I J.n U) v F B (b^16) := by
  have hh (x) : ‖onGroup H x‖ ≤ 1 := by
    rw [onGroup,Complex.norm_real,Real.norm_eq_abs]
    exact h.cap x
  obtain ⟨e,he,hu⟩ := Axes.sampled_cube hr hh h.cube
  refine ⟨_,?_,sum_error hr he h.error⟩
  intro P hp
  refine ⟨add_nonneg (mul_nonneg (exp_pos _).le (hu P).1)
    (avg.nonneg fun _ _ => norm_nonneg _),?_⟩
  intro g u ha
  have ht := B.modes u ha
  exact h.probe hr hp (mode_cap ht g) ((hu P).2 _ (Profile.simple ht hf hr.large g))

theorem Ambient.sampling (h : Ambient D) : QuadraticSampling D := by
  intro I J N U b hi hd hr w A hw hf B
  have hl : I.Long (b^200000) := fun i =>
    (show b^200000 ≤ 100*log N by
      linarith only [hr.length,show 0 ≤ b^200000 by have := hr.large; positivity]).trans
        (hr.old i)
  obtain ⟨Q,H,E,hQ⟩ := h I b hr.large hd hi hr.dim_bound hl (w ∘ unpad I) (fun _ => hw.1 _)
  exact ⟨Q,hQ.small,hQ.tracks hr hf B⟩

end DG
end FourTerm
