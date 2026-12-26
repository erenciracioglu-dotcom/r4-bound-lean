module

public import FourTermBound.DVCXCubeDiff
public import FourTermBound.DVCXIntervals

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Local MeasureTheory Filter
namespace CX
variable {a b m : ℕ} {L C : ℝ}

variable {P : Fin a → Form m} {Q : Fin b → Form m} {s ε X : ℝ}


lemma cube_pi (m : ℕ) : cubeLaw m =
    Measure.pi (fun _ : Fin m => volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  rw [cubeLaw,← Set.pi_univ_Icc, volume_pi, Measure.restrict_pi_pi]
  rfl

lemma slice_add (i : Fin (m+1)) (x : Vec m) (t : ℝ) :
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm (t,x) =
      (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm (0,x) + t • basis i := by
  rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
  funext j
  induction j using Fin.succAboveCases i with
  | x => simp [Fin.insertNthEquiv,basis]
  | p j => simp [Fin.insertNthEquiv,basis,Ne.symm (Fin.succAbove_ne i j)]

theorem cube_bound {f : Vec m → ℝ} (hf : Continuous f) (i : Fin m)
    (hh : ∀ x, |∫ t in (0:ℝ)..1, f (x+t • basis i)| ≤ C) :
    |∫ x, f x ∂cubeLaw m| ≤ C := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ n =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i
    have hp : MeasurePreserving e.symm ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod
        (cubeLaw n)) (cubeLaw (n+1)) := by
      rw [cube_pi,cube_pi]
      exact (measurePreserving_piFinSuccAbove (α:=fun _ => ℝ)
        (fun _ => volume.restrict (Set.Icc (0 : ℝ) 1)) i).symm
    have hi := (hp.integrable_comp_emb e.symm.measurableEmbedding).mpr (cube_int hf)
    rw [← hp.integral_comp' f,integral_prod_symm (fun x => f (e.symm x)) hi,← Real.norm_eq_abs]
    apply (norm_integral_le_of_norm_le_const (C:=C) _).trans
    · simp
    apply Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs,integral_Icc_eq_integral_Ioc]
    have he : (fun t => f (e.symm (t,x))) = fun t => f (e.symm (0,x) + t • basis i) :=
      funext fun t => congrArg f (slice_add i x t)
    rw [he,← intervalIntegral.integral_of_le zero_le_one]
    exact hh _

end CX
end FourTerm
