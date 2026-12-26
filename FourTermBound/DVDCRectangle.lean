module

public import FourTermBound.DVDCPivot

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DC
variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι]
  {q : ℕ} {c b u v t L : ℝ} {f g : α → ℝ}

variable {F : α → β → ℝ} {a : α → ℝ} {w : β → ℝ}

abbrev Cells (q : ℕ) := Fin q × Fin q

def rect (q : ℕ) (F : α → β → ℝ) :=
  av (fun X : Fin q → α => av (fun Y : Fin q → β =>
    ∏ i : Cells q, F (X i.1) (Y i.2)))

def column (F : α → β → ℝ) (Y : Fin q → β) := av (fun x => ∏ i, F x (Y i))

lemma columns (F : α → β → ℝ) (q : ℕ) :
    av (fun Y : Fin q → β => (column F Y)^q) = rect q F := by
  rw [rect,av_swap]
  apply av_congr
  intro Y
  rw [column,av_power]
  simp only [Cells,Fintype.prod_prod_type]

def leaf (w : β → ℝ) (F : α → β → ℝ) (x : α) := av (fun y => w y * F x y)

lemma leaves (w : β → ℝ) (F : α → β → ℝ) (q : ℕ) :
    av (fun x => (leaf w F x)^q) = av (fun Y : Fin q → β =>
      (∏ j, w (Y j)) * column F Y) := by
  simp only [leaf,av_power,prod_mul_distrib]
  rw [av_swap]
  exact av_congr fun Y => av_mul _ _

structure Suitable (q : ℕ) (c : ℝ) (f : α → ℝ) : Prop where
  pos : ∀ x, 0 ≤ f x
  cap : ∀ x, f x ≤ c^q
  mean : av f ≤ c

lemma Suitable.list (h : Suitable q c f) :
    Suitable q (c^q) (fun X : Fin q → α => ∏ i, f (X i)) := by
  refine ⟨fun X => prod_nonneg fun _ _ => h.pos _,fun X => ?_,?_⟩
  · simpa only [prod_const,card_univ,Fintype.card_fin] using
      prod_le_prod₀ (s:=(univ:Finset (Fin q))) (fun i _ => h.pos (X i)) (fun i _ => h.cap (X i))
  rw [← av_power]
  exact pow_le_pow_left₀ (av_nonneg h.pos) h.mean q

theorem two_pivots (hq : 0 < q) (he : Even q) (hc : 1 ≤ c)
    (ha : Suitable q c a) (hw : Suitable q c w) (hr : rect q F ≤ ((c^q)^2)^q) :
    |av (fun x => a x * leaf w F x)| ≤ c^6 := by
  have hp := zero_lt_one.trans_le hc
  have hj := hw.list
  have hm := pivot hq he (one_le_pow₀ hc) (show 0 < (c^q)^2 by positivity)
    hj.pos hj.cap hj.mean (g:=column F) ((columns F q).le.trans hr)
  have hk : av (fun x => (leaf w F x)^q) ≤ (c^4)^q := by
    rw [leaves]
    exact (le_abs_self _).trans (hm.trans_eq (by rw [← pow_add,← pow_mul,← pow_mul,Nat.mul_comm]))
  exact (pivot hq he hc (by positivity) ha.pos ha.cap ha.mean hk).trans_eq (by ring)

end DC
end FourTerm
