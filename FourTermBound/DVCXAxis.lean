module

public import FourTermBound.DVCXPush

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


def AxisBound (P : Fin a → Form m) (Q : Fin b → Form m) (s ε : ℝ) :=
  ∀ (i : Fin a) (r : ℝ), |r| ≤ s → ∀ F : Trial a b, ContDiff ℝ 1 F → (∀ y, |F y| ≤ 1) →
    (∫ z, F (values P z,values Q z) ∂cubeLaw m) -
      evaluate (cubeLaw m) (values P) (values Q) F (r • basis i) ≤ ε

lemma AxisBound.add_step (h : AxisBound P Q s ε) (i : Fin a) {r : ℝ} (hr : |r| ≤ s)
    (v : Vec a) (F : Trial a b) (hd : ContDiff ℝ 1 F) (hf : ∀ y, |F y| ≤ 1) :
    evaluate (cubeLaw m) (values P) (values Q) F v -
      evaluate (cubeLaw m) (values P) (values Q) F (v+r • basis i) ≤ ε := by
  let G : Trial a b := fun q => F (v+q.1,q.2)
  have hg : ContDiff ℝ 1 G := hd.comp ((contDiff_const.add contDiff_fst).prodMk contDiff_snd)
  have ht := h i r hr G hg (fun _ => hf _)
  simpa only [evaluate,add_assoc,G] using ht

lemma AxisBound.telescope (h : AxisBound P Q s ε)
    {v : Vec a} (hv : ∀ i, |v i| ≤ s) (F : Trial a b) (hd : ContDiff ℝ 1 F) (hf : ∀ y, |F y| ≤ 1) :
    (∫ z, F (values P z,values Q z) ∂cubeLaw m) -
      evaluate (cubeLaw m) (values P) (values Q) F v ≤ a*ε := by
  let g := evaluate (cubeLaw m) (values P) (values Q) F
  have ht (I : Finset (Fin a)) : g 0 - g (∑ i ∈ I, v i • basis i) ≤ I.card*ε := by
    induction I using Finset.induction_on with
    | empty => simp
    | @insert i I hi ih =>
      rw [sum_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_comm (v i • basis i)]
      have hs := h.add_step i (hv i) (∑ j ∈ I, v j • basis j) F hd hf
      unfold g at ih ⊢
      linarith only [hs,ih]
  have he : (∑ i, v i • basis i) = v := by
    ext j
    simp [Vec,Finset.sum_apply,basis]
  simpa only [g,evaluate,zero_add,he,card_univ,Fintype.card_fin] using ht univ

lemma AxisBound.borel (h : AxisBound P Q s ε) : ShiftControl (cubeLaw m) (values P) (values Q) s
    (2*(a*ε)) := by
  intro v hv F hf
  exact push_smooth ((meas_values P).prodMk (meas_values Q))
    ((measurable_const.add (meas_values P)).prodMk (meas_values Q)) (h.telescope hv) hf

end CX
end FourTerm
