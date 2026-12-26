module

public import FourTermBound.DVThinLine

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Cubes
namespace Count
open DM
variable {n j l m q : ℕ} {H G : AddSubgroup (Pt j)} {i : Fin j} {x : Pt j}
variable {L : ℕ} {b r : ℝ}
variable {F : Table n j → ℤ} {u : Fin n → Var j} {ε : ℝ}

def Slope (F : Table n j → ℤ) (u : Fin n → Var j) :=
  ∀ (X : Table n j) (i : Fin n) (a c : ℤ),
    F (avg.reset X i (u i) a) - F (avg.reset X i (u i) c) =
      (a-c) * F (Function.update X i (unitAt (u i)))

def testPoint (u : Fin n → Var j) : Table n j := fun i => unitAt (u i)

def blend (u : Fin n → Var j) (s : Finset (Fin n)) (X : Table n j) : Table n j :=
  fun i => if i ∈ s then X i else testPoint u i

lemma Slope.next (h : Slope F u) {i : Fin n} {s : Finset (Fin n)} (hi : i ∉ s)
    (X : Table n j) (a c : ℤ) :
    F (blend u (insert i s) (avg.reset X i (u i) a)) -
      F (blend u (insert i s) (avg.reset X i (u i) c)) =
      (a-c) * F (blend u s X) := by
  have eq (v : ℤ) : blend u (insert i s) (avg.reset X i (u i) v) =
      avg.reset (blend u (insert i s) X) i (u i) v := by
    funext t
    by_cases ht : t=i <;> simp [avg.reset,blend,ht]
  have ee : Function.update (blend u (insert i s) X) i (unitAt (u i)) = blend u s X := by
    funext t
    by_cases ht : t=i <;> simp [blend,ht,hi,testPoint]
  rw [eq,eq,h _ _ a c,ee]

lemma mats_pos (n j L : ℕ) : (mats n j L).Nonempty :=
  Fintype.piFinset_nonempty.mpr fun _ => pool_pos _ _

lemma Slope.step (h : Slope F u) {i : Fin n} {s : Finset (Fin n)} (hi : i ∉ s)
    (hr : 0 < r) (hε : 0 < ε) (hL : 1 ≤ ε*L) :
    freq (mats n j L) (fun X => |(F (blend u (insert i s) X):ℝ)| < ε*L*r) ≤
      freq (mats n j L) (fun X => |(F (blend u s X):ℝ)| < r) + 2*ε := by
  let S := fun (_ : Fin n) (_ : Var j) => band L
  have hn : (avg.rectangle S).Nonempty := mats_pos n j L
  change avg (avg.rectangle S) _ ≤ avg (avg.rectangle S) _ + _
  rw [← avg.refresh_entry S hn i (u i),← avg.const hn (2*ε),← avg.add]
  apply avg.mono
  intro X _
  by_cases he : |(F (blend u s X):ℝ)| < r
  · rw [ite_eq_left he]
    apply (avg.bound (band_pos L) (a:=1) (fun z _ => by split <;> norm_num)).trans
    linarith only [hε]
  rw [ite_eq_right he,zero_add]
  exact thin hr hε hL (h.next hi X) (le_of_not_gt he)

theorem Slope.small (h : Slope F u) (hu : 1 ≤ |(F (testPoint u):ℝ)|) (hε : 0 < ε)
    (hL : 1 ≤ ε*L) :
    freq (mats n j L) (fun X => |(F X:ℝ)| < (ε*L)^n) ≤ n*(2*ε) := by
  have hd (s : Finset (Fin n)) : freq (mats n j L)
      (fun X => |(F (blend u s X):ℝ)| < (ε*L)^s.card) ≤ s.card*(2*ε) := by
    induction s using Finset.induction_on with
    | empty =>
      have he (X : Table n j) : blend u ∅ X = testPoint u := by funext i; simp [blend]
      simp [he,freq,avg,not_lt.mpr hu]
    | @insert i s hi ih =>
      rw [card_insert_of_notMem hi,pow_succ',Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact (h.step hi (pow_pos (by linarith only [hL]) _) hε hL).trans (add_le_add_left ih _)
  have he (X : Table n j) : blend u univ X = X := by funext i; simp [blend]
  simpa [he] using hd univ

end Count
end Cubes
end FourTerm
