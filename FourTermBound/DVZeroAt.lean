module

public import FourTermBound.DVSignals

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

variable {r : ℕ} {ι : Type}

def pull (V : Fin n → Pt m) (L : ι → Pt m) (i : ι) : Pt n :=
  fun j => pairing (V j) (L i)

lemma Vanish.pullback {V : Fin n → Pt m} {L : ι → Pt m} {c : Pt n}
    (h : Vanish q (pull V L) c) : Vanish q L (CY.combine V c) := by
  intro i
  rw [pairing_combine]
  exact h i

def ZeroAt (r p e : ℕ) :=
  ∀ m, 8*r^2 + 9 ≤ m → ∀ F : Fin r → Form m,
    ∃ x, ¬ Matches p x 0 ∧ ∀ i, ((p^e:ℕ):ℤ) ∣ value (F i) x

def CommonZeros : Prop := ∀ r p e, 0 < r → Nat.Prime p → ZeroAt r p e

theorem ZeroAt.constrained [Fintype ι] (hz : ZeroAt r p e) (hp : p.Prime)
    (L : ι → Pt m) (h : 8*r^2 + 9 + Fintype.card ι ≤ m) (F : Fin r → Form m) :
    ∃ x, ¬ Matches p x 0 ∧ Vanish (p^e) L x ∧ ∀ i, ((p^e:ℕ):ℤ) ∣ value (F i) x := by
  obtain ⟨V,hV,hv⟩ := free_kernel hp e L h
  obtain ⟨c,hc,ht⟩ := hz _ le_rfl (fun i => restrictForm (F i) V)
  refine ⟨combine V c,fun h' => hc (hV c h'), Vanish.combine hv c,fun i => ?_⟩
  rw [← restrict_value]
  exact ht i

theorem ZeroAt.response [Fintype ι] (hz : ZeroAt r p e) (hp : p.Prime)
    (L : ι → Pt m) (h : 8*r^2 + 9 + Fintype.card ι ≤ n) (F : Fin r → Form m)
    (P : Fin n → Pt m) (hP : Onto P p) :
    ∃ x, ¬ Matches p (linear P x) 0 ∧ Vanish (p^e) L x ∧
      ∀ i, ((p^e:ℕ):ℤ) ∣ value (F i) x := by
  obtain ⟨T,hT⟩ := right_inverse hP
  obtain ⟨c,hc,hL,hF⟩ := hz.constrained hp (pull (column T) L) h
    (fun i => restrictForm (F i) (column T))
  refine ⟨combine (column T) c,?_,hL.pullback,fun i => ?_⟩
  · rw [combine_column]
    exact fun h' => hc ((hT c).symm.trans h')
  · rw [← restrict_value]
    exact hF i

theorem CommonZeros.pairs (hz : CommonZeros) : PairChoice := by
  intro j s n a d k r p e D ι κ iι iκ L R b hp hd hg hb hr
  have ha : 0 < a := by
    by_contra! h
    exact hb (fun i => False.elim (by have := i.isLt; omega))
  obtain ⟨row,col,hn⟩ := (hg p hp hd).2 b hb
  let A := fun i => axis (row i)
  obtain ⟨B,hB,hv⟩ := free_kernel hp e (pull A R) hr
  let Y := fun i => combine A (B i)
  have hs : Onto (measures D b Y) p := independent_signals hp hn hB
  obtain ⟨x,hx,hL,hF⟩ := (hz (a+k) p e (by omega) hp).response hp L le_rfl (pieces D) _ hs
  rw [Matches.zero_iff] at hx
  push Not at hx
  obtain ⟨i,hi⟩ := hx
  rw [measure_eq] at hi
  exact ⟨x,Y i,hL,(hv i).pullback,hF,hi⟩

end CY
end FourTerm
