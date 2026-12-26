module

public import FourTermBound.DVDELength

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DE
variable {I : Box} {m n d k q D Q t : ℕ} {a b c u v r R L : ℝ}
  {V W : Progressions I.n} {x y : Vec I.n}

variable {z w : Pt I.n}

variable {A : Pt m →+ Vec I.n} {p : Pt m}

/-- The records for a stretch that uses one fixed frequency list. -/
structure Stretch (I : Box) (A : Pt m →+ Vec I.n) (L : ℝ) (D t : ℕ) : Prop where
  sums : Sums I A L D t
  count : (t:ℝ) ≤ 6*m*L

lemma Stretch.first (A : Pt m →+ Vec I.n) (D : ℕ) (hl : 100 ≤ L) :
    Stretch I A L D 0 := by
  have : 0 < L := by linarith only [hl]
  exact ⟨Sums.start ..,by simp; positivity⟩

lemma ceiling (hl : 100 ≤ L) (hm : (m:ℝ) ≤ L) : 2*(6*m*L+1) ≤ exp L := by
  have h₂ : L*L/16 ≤ exp (L/2) := by
    have ht := mul_self_le_mul_self (show 0 ≤ L/4 by linarith) ((le_add_of_nonneg_right
      zero_le_one).trans (add_one_le_exp (L/4)))
    rw [← exp_add,show L/4+L/4 = L/2 by ring] at ht
    linarith only [ht]
  have h₃ : 200 ≤ exp (L/2) := by
    nlinarith only [h₂,hl]
  have ht := mul_le_mul h₂ h₃ (by norm_num) (exp_pos _).le
  rw [← exp_add,add_halves] at ht
  nlinarith only [ht,hl,hm]

theorem Stretch.next (hs : Stretch I A L D t) (hl : 100 ≤ L) (hm : (m:ℝ) ≤ L)
    (hp : ∀ i, |(p i:ℝ)| ≤ exp L) (h : Step I D Q L (A p)) :
    Stretch I A L Q (t+1) := by
  have hc := ceiling hl hm
  have ht : 2*(t:ℝ) ≤ exp (2*L) := by
    linarith only [hs.count,hc,exp_monotone (show L ≤ 2*L by linarith only [hl])]
  have ha := hs.sums.advance h hp ht
  refine ⟨ha,ha.bound (by linarith only [hl]) ?_⟩
  push_cast
  linarith only [hs.count,hc,exp_pos L]

theorem Stretch.change (hs : Stretch I A L D t) (hl : 100 ≤ L) (hm : (m:ℝ) ≤ L)
    (hp : ∀ i, |(p i:ℝ)| ≤ exp L)
    (h : Siblings V W D) (hv : DI.Slice L I V) (hw : DI.Slice L I W)
    (hn : (I.n:ℝ) ≤ L) (hi : I.Long (12*L))
    (hh : 2*exp (-L) ≤ ‖phase V c (A p) - phase W c (A p)‖) :
    Stretch I A L V.step (t+1) :=
  hs.next hl hm hp (h.step_of_gap hv hw (by linarith only [hl]) hn hi hh)

end DE
end FourTerm
