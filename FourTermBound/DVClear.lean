module

public import FourTermBound.DVSmallCover

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing
namespace CY
open DQ
variable {j s n a d k m p e q : ℕ} {D : System j s n a d k} {W : Inverse D}

variable {l r : ℕ}

theorem omit_small (hp : p.Prime) (e : ℕ) (hl : 0 < l)
    (hr : n ≤ r) (hr' : 0 < r) (U : Fin m → Pt n) :
    ∃ E : Finset (Fin m), E.card < r*l ∧
      ∀ b, (visible (p^e) U b).card < l → visible (p^e) U b ⊆ E := by
  obtain ⟨s,hs,hc⟩ := small_cover hp e l U
  refine ⟨_,?_,hs.2⟩
  apply card_biUnion_le.trans_lt
  apply lt_of_le_of_lt (sum_le_sum (g:=fun _ => l-1)
    (fun x hx => Nat.le_sub_one_of_lt (hs.1 x hx)))
  rw [sum_const,smul_eq_mul]
  exact (Nat.mul_le_mul_right _ (hc.trans hr)).trans_lt (Nat.mul_lt_mul_of_pos_left
    (Nat.sub_lt hl zero_lt_one) hr')

def head (a : ℕ) {k : ℕ} (u : Pt (a+k)) : Pt a := fun i => u (Fin.castAdd k i)

def Strong (p h a : ℕ) {k : ℕ} (U : Fin m → Pt (a+k)) :=
  ∀ y, ¬ Matches p y 0 → h ≤ (visible p (fun i => head a (U i)) y).card

def clearCols (E : Finset (Fin m)) (U : Fin m → Pt n) : Fin n → Pt m :=
  fun i j => if j ∈ E then 0 else U j i

def front (a : ℕ) {k : ℕ} (L : Fin (a+k) → Pt m) : Fin a → Pt m :=
  fun i => L (Fin.castAdd k i)

lemma lift_onto_power {L : Fin a → Pt m} (h : Onto L p) (e : ℕ) : Onto L (p^e) := by
  induction e with
  | zero => exact fun y => ⟨0,fun _ => by simp⟩
  | succ e ih => rw [pow_succ]; exact ih.prod h

lemma pairing_div {z : Pt n} (h : Matches q z 0) (y : Pt n) :
    (q:ℤ) ∣ pairing y z :=
  dvd_sum fun i _ => dvd_mul_of_dvd_right (Matches.zero_iff.mp h i) _

lemma Strong.onto {U : Fin m → Pt (a+k)} {E : Finset (Fin m)}
    (hp : p.Prime) (h : Strong p l a U) (he : E.card < l) (e : ℕ) :
    Onto (front a (clearCols E U)) (p^e) := by
  apply lift_onto_power
  intro y
  by_contra hh
  obtain ⟨z,hz,hn⟩ := separate hp.pos hh
  have hs : visible p (fun i => head a (U i)) z ⊆ E := by
    intro i hi
    by_contra ht
    exact visible_iff.mp hi (by simpa only [pairing,column,front,clearCols,ite_eq_right ht,head] using hz i)
  exact he.not_ge ((h z (fun h' => hn (pairing_div h' y))).trans (card_le_card hs))

lemma clear_kills {E : Finset (Fin m)} {U : Fin m → Pt n} {b : Pt n}
    (he : visible q U b ⊆ E) (t : Pt m) : (q:ℤ) ∣ pairing (linear (clearCols E U) t) b := by
  rw [pairing_column]
  apply dvd_sum
  intro i _
  apply dvd_mul_of_dvd_left
  by_cases h : i ∈ E
  · simp [column,clearCols,h,pairing]
  · have hn := not_not.mp (mt (fun h' => he (visible_iff.mpr h')) h)
    simpa only [pairing,column,clearCols,ite_eq_right h] using hn

end CY
end FourTerm
