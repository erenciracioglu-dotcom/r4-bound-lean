module

public import FourTermBound.DVGradient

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

def forms (D : System j s n a d k) : Fin (a+k) → Polynomial D.m s n :=
  Fin.append D.P D.Z

def horizontal (D : System j s n a d k) (i : Fin d) : Pt D.m :=
  fun l => (D.X i).l (.inl l)

def extra (Q : Polynomial m s n) (i : Fin s ⊕ Fin n) : Pt m :=
  fun b => Q.hessian (.inl b) (.inr i)

abbrev Tests (j s n a d k : ℕ) := Fin j ⊕ Fin d ⊕ Fin (a+k) × ((Fin s ⊕ Fin n) ⊕ Fin j)

def tests (W : Inverse D) : Tests j s n a d k → Pt D.m :=
  Sum.elim D.V (Sum.elim (horizontal D) fun i =>
    Sum.elim (extra (forms D i.1))
      (fun t => linear (symm (top (forms D i.1))) (column W.T t)) i.2)

def Vanish {ι : Type} (q : ℕ) (L : ι → Pt m) (x : Pt m) :=
  ∀ i, (q:ℤ) ∣ pairing x (L i)

lemma Vanish.combine {ι κ : Type} [Fintype κ] {L : ι → Pt m} {V : κ → Pt m}
    (h : ∀ j, Vanish q L (V j)) (c : κ → ℤ) : Vanish q L (combine V c) := by
  intro i
  rw [pairing_combine]
  exact dvd_sum fun j _ => dvd_mul_of_dvd_right (h j i) _

lemma Vanish.times {ι : Type} {L : ι → Pt m} {x : Pt m} (h : Vanish q L x)
    (g : ℕ) : Vanish q L (times g x) := by
  intro i
  rw [pairing_times]
  exact dvd_mul_of_dvd_right (h i) _

lemma Vanish.site {x : Pt D.m} (h : Vanish q (tests W) x) :
    Matches q (linear D.V x) 0 := by
  rw [Matches.zero_iff]
  intro i
  change (q:ℤ) ∣ pairing (D.V i) x
  rw [pairing_comm]
  exact h (.inl i)

lemma Vanish.horizontal {x : Pt D.m} (h : Vanish q (tests W) x) (r : Pt D.m)
    (u : Pt s) (v : Pt n) :
    Matches q (D.horiz (r+x) u v) (D.horiz r u v) := by
  intro i
  have he := h (.inr (.inl i))
  change (q:ℤ) ∣ pairing x (CY.horizontal D i) at he
  rw [pairing_comm] at he
  simp only [System.horiz,Line.eval,Fintype.sum_sum_type,args,Sum.elim_inl,Sum.elim_inr,
    Pi.add_apply,mul_add,sum_add_distrib]
  simp only [pairing,CY.horizontal] at he
  simpa only [add_sub_add_left_eq_sub,add_sub_add_right_eq_sub,add_sub_cancel_left] using he

lemma Vanish.param {x : Pt D.m} (h : Vanish q (tests W) x)
    (i : Pt j) (u : Pt s) (v : Pt n) (t : Pt D.m) :
    Matches q (W.param i u v (t+x)) (W.param i u v t + DQ.times D.h x) := by
  unfold Inverse.param Inverse.project
  rw [times_add,← add_assoc,System.site_add,add_right_comm (D.base + _)]
  have hs := (h.times D.h).site
  have hh := ((Matches.same q i).sub ((Matches.same q
    (D.site (D.base + DQ.times D.h t) u v)).add hs)).linear W.T
  rw [add_zero] at hh
  exact ((Matches.same _ _).add hh).add (Matches.same _ _)

end CY
end FourTerm
