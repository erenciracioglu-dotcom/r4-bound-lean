module

public import FourTermBound.DVSampleTrimmed
public import FourTermBound.DVPairLoss

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DI.Sample
variable {I J : Box} {n m N : ℕ} {f : Pt I.n → ℝ} {a c b t : ℝ}

variable {ε : ℝ} {U : Fin I.n → ℕ} {V : Slopes I.n J.n} {P : Path I.n J.n}

theorem many (hu : allowance (N:=N) I J U ε) (hN : ∀ j, J.H j ≤ N)
    (hf : Sparse I f) (he : 0 ≤ ε) (he' : ε ≤ 1/10) (hc : c ≤ 1) :
    c * avg I.sites f - 2*ε*I.n ≤ (rule I J.n U).prob (reaches I J f c) := by
  let Q := rule I J.n U
  have hp : 0 ≤ (1-c)*avg I.sites f :=
    mul_nonneg (sub_nonneg.mpr hc) (avg.nonneg fun _ h => (hf.bounds _ h).1)
  have hh : Q.apply (restricted I J ε f) - Q.prob (reaches I J f c) ≤
      (1-c)*avg I.sites f := by
    rw [Rule.prob,← Rule.sub]
    apply Q.cap hp
    intro P hP
    by_cases hx : P.2 ∈ I.interior ε
    · have hi := inside hu hN hP hx
      rw [restricted,ite_eq_left hx]
      by_cases hv : (1-c)*avg I.sites f ≤ value J f P
      · rw [ite_eq_left (show reaches I J f c P from ⟨hi,hv⟩)]
        exact (sub_nonpos.mpr (capped hf hi)).trans hp
      rw [ite_eq_right (show ¬ reaches I J f c P from fun h => hv h.2),sub_zero]
      exact le_of_not_ge hv
    rw [restricted,ite_eq_right hx]
    exact (sub_nonpos.mpr (by split <;> norm_num)).trans hp
  change _ ≤ Q.prob _
  have he0 := mean hu hN hf he he'
  change _ ≤ Q.apply _ at he0
  linarith only [he0,hh]

def good (I J : Box) (f : Pt I.n → ℝ) (c : ℝ) (P : Path I.n J.n) : Prop :=
  reaches I J f c P ∧ Set.InjOn (site P) J.sites

theorem productive (i : Fin I.n) (hu : allowance (N:=N) I J U ε) (hN : ∀ j, J.H j ≤ N)
    (hf : Sparse I f) (he : 0 ≤ ε) (he' : ε ≤ 1/10) (hc : c ≤ 1)
    (hh : 2*ε*I.n ≤ c * avg I.sites f / 4)
    (hv : (J.sites.card:ℝ)^2/(2*(U i:ℝ)+1) ≤ c * avg I.sites f / 4) :
    c * avg I.sites f / 2 ≤ (rule I J.n U).prob (good I J f c) := by
  apply le_trans _ ((Rule.discard (rule I J.n U) (reaches I J f c)
    (fun p => ¬ Set.InjOn (site p) J.sites)).trans
      (Rule.prob_mono (fun _ _ h => ⟨h.1,not_not.mp h.2⟩)))
  linarith only [hh,(singular i J).trans hv,many hu hN hf he he' hc]

theorem good.sparse_input (h : good I J f c P) (hf : Sparse I f) :
    Sparse J (f ∘ site P) := sparse hf h.1.1 h.2

end DI.Sample
end FourTerm
