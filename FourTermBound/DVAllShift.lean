module

public import FourTermBound.DVTranslate

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace Box
variable (I : Box)

lemma all_shift (F : Pt I.n → ℂ) (hf : ∀ k, ‖F k‖ ≤ 1)
    (r : Pt I.n) (hr : ∀ i, 0 ≤ r i) {ε : ℝ} (he : ∀ i, 2*(r i:ℝ)/I.H i ≤ ε) :
    ‖cavg I.sites (fun x => F (x+r)) - cavg I.sites F‖ ≤ I.n*ε := by
  have hs (S : Finset (Fin I.n)) :
      ‖cavg I.sites (fun x => F (x+∑ i ∈ S, (r i).toNat • axis i)) -
        cavg I.sites F‖ ≤ S.card*ε := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      let v := ∑ j ∈ s, (r j).toNat • axis j
      have ha := I.move_shift i (r i).toNat (fun x => F (x+v)) (fun _ => hf _)
      rw [sum_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm _ ε]
      simp only [add_assoc,show ((r i).toNat:ℝ) = r i by exact_mod_cast Int.toNat_of_nonneg (hr i)] at ha
      exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (ha.trans (he i)) ih)
  have ht : ∑ i, (r i).toNat • axis i = r := by
    funext i
    simp [axis,Pi.single_apply,max_eq_left (hr i)]
  simpa only [ht,card_univ,Fintype.card_fin] using hs univ

theorem real_shift (F : Pt I.n → ℝ) (hf : ∀ k, |F k| ≤ 1)
    (r : Pt I.n) (hr : ∀ i, 0 ≤ r i) {ε : ℝ} (he : ∀ i, 2*(r i:ℝ)/I.H i ≤ ε) :
    |avg I.sites (fun x => F (x+r)) - avg I.sites F| ≤ I.n*ε := by
  have h := I.all_shift (fun x => F x) (fun k => by
    rw [Complex.norm_real,Real.norm_eq_abs]; exact hf k) r hr he
  rwa [cavg.cast,cavg.cast,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at h

end Box
end FourTerm
