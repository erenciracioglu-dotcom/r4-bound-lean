module

public import FourTermBound.DVFamily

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

namespace Family
variable (F : Family W q m)

abbrev Earlier (a k m : ℕ) := Fin (a+k) × Fin m

def onV : (Tests j s n a d k ⊕ Earlier a k m ⊕ Earlier a k m) → Pt D.m :=
  Sum.elim (tests W) (Sum.elim
    (fun i => linear (symm (pieces D i.1)) (F.V i.2))
    (fun i => linear (symm (pieces D i.1)) (F.Y i.2)))

def onY : Earlier a k m → Pt D.m :=
  fun i => linear (symm (pieces D i.1)) (F.V i.2)

def extend (x y : Pt D.m) (hx : Vanish q F.onV x) (hy : Vanish q F.onY y)
    (hz : ∀ l, (q:ℤ) ∣ value (pieces D l) x) : Family W q (m+1) where
  V := cons x F.V
  Y := cons y F.Y
  plane := by
    refine ⟨?_,?_,?_⟩
    · intro i
      refine Fin.cases ?_ (fun b => ?_) i
      · exact fun l => hx (.inl l)
      · simpa only [cons_succ] using F.plane.silent b
    · intro l i
      refine Fin.cases (hz l) (fun b => ?_) i
      simpa only [cons_succ] using F.plane.zero l b
    · intro l i j
      induction i using Fin.cases <;> induction j using Fin.cases <;> simp only [cons_zero,cons_succ]
      · exact fun h => False.elim (h rfl)
      · next b => exact fun _ => hx (.inr (.inl (l,b)))
      · next b => rw [polar_comm]; exact fun _ => hx (.inr (.inl (l,b)))
      · next b c => exact fun h => F.plane.perp l b c (fun e => h (congrArg Fin.succ e))
  off := by
    intro l i j
    induction i using Fin.cases <;> induction j using Fin.cases <;> simp only [cons_zero,cons_succ]
    · exact fun h => False.elim (h rfl)
    · next b => exact fun _ => hy (l,b)
    · next b => rw [polar_comm]; exact fun _ => hx (.inr (.inr (l,b)))
    · next b c => exact fun h => F.off l b c (fun e => h (congrArg Fin.succ e))

lemma rows_extend (x y : Pt D.m) (hx : Vanish q F.onV x) (hy : Vanish q F.onY y)
    (hz : ∀ l, (q:ℤ) ∣ value (pieces D l) x) :
    (F.extend x y hx hy hz).rows = cons (fun i => polar (top (D.P i)) y x) F.rows := by
  funext i
  refine Fin.cases ?_ (fun b => ?_) i
  · funext l
    simp only [extend,rows,head,cross,pieces,forms,cons_zero,Fin.append_left]
  · funext l
    simp only [extend,rows,head,cross,cons_succ]

end Family

def PairChoice : Prop :=
  ∀ (j s n a d k r p e : ℕ) (D : System j s n a d k)
    (ι κ : Type) [Fintype ι] [Fintype κ] (L : ι → Pt D.m) (R : κ → Pt D.m) (b : Pt a),
    p.Prime → p ∣ D.M → D.Good r → ¬ Matches p b 0 →
    8*(a+k)^2 + 9 + Fintype.card ι + Fintype.card κ ≤ r →
    ∃ x y, Vanish (p^e) L x ∧ Vanish (p^e) R y ∧
      (∀ l, ((p^e:ℕ):ℤ) ∣ value (pieces D l) x) ∧
      ¬ (p:ℤ) ∣ pairing (fun i => polar (top (D.P i)) y x) b

end CY
end FourTerm
