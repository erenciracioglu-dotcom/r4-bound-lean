module

public import FourTermBound.DVSheetPositions
public import FourTermBound.DVSheetAtom

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DN
namespace Sheet
open DQ.Random
variable {q n l a t : ℕ}

variable [NeZero q] {Q : Rule (Cube q a n l)}

/-- Independence under replacement by the stated univariate
law at every mixed position in the comparison distribution. -/
def Independent (t : ℕ) (Q : Rule (Cube q a n l)) : Prop :=
  ∀ i : Key a n l, ∃ D, Single q t D ∧ ∀ g : Cube q a n l → ℝ,
    Q.apply g = Q.apply (fun X => D fun v => g (put X i v))

lemma one_step (h : Independent t Q) (hq : q ≤ t)
    (V : Cube q a n l) (R : Cube q a n l → Prop) {s : Finset (Key a n l)}
    {i : Key a n l} (hi : i ∉ s) :
    Q.prob (fun X => R (add X V (insert i s))) ≤
      Q.prob (fun X => R (add X V s)) + cost t := by
  obtain ⟨D,hd,he⟩ := h i
  let f (X : Cube q a n l) : ℝ := if R X then 1 else 0
  change Q.apply (fun X => f (add X V (insert i s))) ≤ Q.apply (fun X => f (add X V s)) + cost t
  rw [he (fun X => f (add X V (insert i s))),he (fun X => f (add X V s))]
  have hh := Q.cap (f:=fun _ => cost t) (show 0 ≤ cost t by unfold cost;positivity)
    (fun _ _ => le_rfl)
  apply le_trans _ (add_le_add le_rfl hh)
  rw [← Q.add]
  apply Q.mono
  intro X _
  simp_rw [insert_eq X V hi]
  exact hd.variation hq (fun v => f (add (put X i v) V s))
    (fun _ => by unfold f;split <;> norm_num) (read V i)

lemma replace_some (h : Independent t Q) (hq : q ≤ t)
    (V : Cube q a n l) (R : Cube q a n l → Prop) (s : Finset (Key a n l)) :
    Q.prob (fun X => R (add X V s)) ≤ Q.prob R + (s.card:ℝ)*cost t := by
  induction s using Finset.induction_on with
  | empty => simp [add_empty]
  | @insert i s hi ih =>
    apply (one_step h hq V R hi).trans
    rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,← add_assoc]
    exact add_le_add ih le_rfl

theorem comparisons (h : Independent t Q) (hq : q ≤ t) :
    Close Q id ((a:ℝ)*(n*l)*cost t) := by
  apply Rule.shifted
  intro V R
  simpa only [id,add_all,card_univ,Key,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
    using replace_some h hq V R univ

end Sheet
end DN
end FourTerm
