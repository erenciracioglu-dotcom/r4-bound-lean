module

public import FourTermBound.DVRowCost

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Signal
open Grid DJ Shifts
variable {n k d : ℕ} {β : Type} {s : Finset β} {F : Test d k}
  {a : β → ℝ} {X : β → Vec d} {Z : β → Vec k} {z : Vec k}
  {b r ε δ η : ℝ}

variable {x y w : Pair d k} {H : AddSubgroup (Vec k)}
  {m q : ℕ} {G : Law d k}

variable {B : ℝ} {θ φ l u v : β → Vec m} {ok : (β → Pair d k) → Prop}

open DK Matrix
namespace Selection
variable {R : Finset (Pt m)} {S : Frame m}

variable {T : Inserted F H s r m}
  {D : DJ.Expansion F (b^2)}
  {Y E N : β → Vec m} {p : β → Pt m}

def rowsAt (T : Inserted F H s r m) (a : β → ℝ) (θ : β → Vec m) :=
  important T.cost s a T.test θ

def agrees (S : Frame m) (s : Finset β) (θ Y E N : β → Vec m) :=
  ∀ i ∈ s, ∀ j, j ∉ S.free →
    rowValue (S.M j) (θ i) + Y i j = E i j + N i j

def sub (S : Frame m) (Y E N : β → Vec m) (i : β) :=
  inverse S (E i) + inverse S (-Y i) + inverse S (N i)

lemma match_rows (h : Basis (rowsAt T a θ) S) (he : agrees S s θ Y E N) :
    T.matched a θ (sub S Y E N) := by
  intro i hi
  apply h.equal
  intro j hj
  rw [sub,char_add,char_add,solves,solves,solves,Pi.neg_apply]
  linarith only [he i hi j hj]

lemma move_integer (W : Coordinates F H s b B r m)
    (he : ∀ i ∈ s, l i = inverse S (E i) + asReal (p i)) (i : β) (hi : i ∈ s)
    (c : Vec m) :
    equivalent F H (W.test.formula i (sub S Y E N i+c))
      (W.test.formula i (l i+inverse S (-Y i)+inverse S (N i)+c)) := by
  rw [he i hi,show inverse S (E i) + asReal (p i) + inverse S (-Y i) + inverse S (N i) + c =
    sub S Y E N i+c+asReal (p i) by unfold sub; abel]
  exact (W.reduce i hi _ _).symm

lemma reordered (W : Coordinates F H s b B r m)
    (he : ∀ i ∈ s, l i = inverse S (E i) + asReal (p i))
    (ho : ∀ c : Vec m, Bounded c 1 →
       ok (W.reassemble l (fun i => inverse S (-Y i)) (fun i => inverse S (N i)) c)) :
    W.test.outputs a θ (sub S Y E N) ok := by
  intro c _
  obtain ⟨p',hp'⟩ := floor_reduce c
  refine ⟨_,ho _ hp',fun i hi => ?_⟩
  apply (W.reduce i hi (sub S Y E N i+c) p').symm.trans
  rw [add_assoc]
  apply (move_integer W he i hi _).trans
  exact W.assemble _ hi l (fun t => inverse S (-Y t)) (fun t => inverse S (N t)) _

theorem contact (W : Coordinates F (hidden D s a X Z) s b B r m)
    (ht : ∀ i ∈ s, equivalent F (hidden D s a X Z) (X i,Z i) (W.test.formula i (θ i)))
    (h : Basis (rowsAt W.test a θ) S)
    (hs : agrees S s θ Y E N)
    (he : ∀ i ∈ s, l i = inverse S (E i) + asReal (p i))
    (ho : ∀ c : Vec m, Bounded c 1 →
       ok (W.reassemble l (fun i => inverse S (-Y i)) (fun i => inverse S (N i)) c)) :
    Contact b r F s a X Z ok :=
  ⟨D,m,W.test,θ,sub S Y E N,ht,match_rows h hs,reordered W he ho⟩

end Selection

end Signal
end FourTerm
