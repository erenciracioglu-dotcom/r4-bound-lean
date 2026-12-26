module

public import FourTermBound.DVPivotSystem

@[expose] public section

/-!
# The pivot theorem with a part of the inserted variable left outside the pivots

Written by Claude (step C6 for `SampleContacts`; DS section 4). Astra's
`Signal.Selection.contact` replaces the whole inserted variable `θ i` by
`inverse S` of its pivot row values. In DS section 4 only the part `D v`
that is linear in the kept variables is replaced (formula (8)); the constant
`c(z)` in the kept variables stays as it is, so that it is not multiplied by
the frozen variables a second time. Here `θ i = θ' i + κ i`, the pivot
identities are asked of `θ'` only, and `κ i` is carried into the left
factor unchanged. With `κ = 0` this is Astra's theorem.
-/

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DX
open Grid DJ Shifts Signal Signal.Selection DK Matrix

variable {k d m : ℕ} {β : Type} {s : Finset β} {F : Test d k}
  {a : β → ℝ} {X : β → Vec d} {Z : β → Vec k} {b r Bd : ℝ}
  {H : AddSubgroup (Vec k)} {θ θ' l κ Y E N : β → Vec m}
  {ok : (β → Signal.Pair d k) → Prop} {S : Frame m}
  {T : Inserted F H s r m} {p : β → Pt m}

lemma match_rows_shift (h : Basis (rowsAt T a θ) S) (hκ : ∀ i ∈ s, θ i = θ' i + κ i)
    (he : agrees S s θ' Y E N) :
    T.matched a θ (fun i => sub S Y E N i + κ i) := by
  intro i hi
  apply h.equal
  intro j hj
  show rowValue (S.M j) (sub S Y E N i + κ i) = rowValue (S.M j) (θ i)
  have e1 : rowValue (S.M j) (sub S Y E N i + κ i) =
      rowValue (S.M j) (sub S Y E N i) + rowValue (S.M j) (κ i) := by
    rw [char_add]
  have e2 : rowValue (S.M j) (θ i) =
      rowValue (S.M j) (θ' i) + rowValue (S.M j) (κ i) := by
    rw [hκ i hi,char_add]
  have e3 : rowValue (S.M j) (sub S Y E N i) = rowValue (S.M j) (θ' i) := by
    unfold Selection.sub
    rw [char_add,char_add,solves,solves,solves,Pi.neg_apply]
    linarith only [he i hi j hj]
  rw [e1,e2,e3]

lemma move_integer_shift (W : Coordinates F H s b Bd r m)
    (he : ∀ i ∈ s, l i = inverse S (E i) + κ i + asReal (p i)) (i : β) (hi : i ∈ s)
    (c : Vec m) :
    equivalent F H (W.test.formula i (sub S Y E N i + κ i + c))
      (W.test.formula i (l i + inverse S (-Y i) + inverse S (N i) + c)) := by
  rw [he i hi,show inverse S (E i) + κ i + asReal (p i) + inverse S (-Y i) +
    inverse S (N i) + c = sub S Y E N i + κ i + c + asReal (p i) by unfold Selection.sub; abel]
  exact (W.reduce i hi _ _).symm

lemma reordered_shift (W : Coordinates F H s b Bd r m)
    (he : ∀ i ∈ s, l i = inverse S (E i) + κ i + asReal (p i))
    (ho : ∀ c : Vec m, Bounded c 1 →
       ok (W.reassemble l (fun i => inverse S (-Y i)) (fun i => inverse S (N i)) c)) :
    W.test.outputs a θ (fun i => sub S Y E N i + κ i) ok := by
  intro c _
  obtain ⟨p',hp'⟩ := floor_reduce c
  refine ⟨_,ho _ hp',fun i hi => ?_⟩
  apply (W.reduce i hi (sub S Y E N i + κ i + c) p').symm.trans
  have e : sub S Y E N i + κ i + c + asReal p' =
      sub S Y E N i + κ i + (c + asReal p') := by abel
  rw [e]
  apply (move_integer_shift W he i hi _).trans
  exact W.assemble _ hi l (fun t => inverse S (-Y t)) (fun t => inverse S (N t)) _

/-- Astra's pivot theorem with a part `κ` of the inserted variable that is
not passed through the pivots. -/
theorem contact_shift {D : DJ.Expansion F (b^2)}
    (W : Coordinates F (hidden D s a X Z) s b Bd r m)
    (ht : ∀ i ∈ s, equivalent F (hidden D s a X Z) (X i,Z i) (W.test.formula i (θ i)))
    (h : Basis (rowsAt W.test a θ) S) (hκ : ∀ i ∈ s, θ i = θ' i + κ i)
    (hs : agrees S s θ' Y E N)
    (he : ∀ i ∈ s, l i = inverse S (E i) + κ i + asReal (p i))
    (ho : ∀ c : Vec m, Bounded c 1 →
       ok (W.reassemble l (fun i => inverse S (-Y i)) (fun i => inverse S (N i)) c)) :
    Contact b r F s a X Z ok :=
  ⟨D,m,W.test,θ,fun i => sub S Y E N i + κ i,ht,match_rows_shift h hκ hs,
    reordered_shift W he ho⟩

end DX
end FourTerm
