module

public import FourTermBound.DVClassMean
public import FourTermBound.DVBlocks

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


variable {α β : Type} {s t : Finset α} {f : α → ℝ}

lemma drop_bound (ht : t.Nonempty) (h : t ⊆ s) (hc : (1-r)*s.card ≤ (t.card:ℝ))
    (hf : ∀ x ∈ s, 0 ≤ f x ∧ f x ≤ 1) : avg t f - avg s f ≤ r := by
  have hs := ht.mono h
  have he : (t.card:ℝ) ≤ s.card := Nat.cast_le.mpr (card_le_card h)
  have hu : avg t f ≤ 1 := avg.bound ht fun x hx => (hf x (h hx)).2
  have hw : (t.card:ℝ) * avg t f ≤ (s.card:ℝ) * avg s f := by
    have hp : 0 < (s.card:ℝ) := by exact_mod_cast card_pos.mpr hs
    have hq : 0 < (t.card:ℝ) := by exact_mod_cast card_pos.mpr ht
    rw [avg,avg,mul_div_cancel₀ _ hq.ne',mul_div_cancel₀ _ hp.ne']
    exact sum_le_sum_of_subset_of_nonneg h fun x hx _ => (hf x hx).1
  apply le_of_mul_le_mul_left _ (show 0 < (s.card:ℝ) by exact_mod_cast card_pos.mpr hs)
  linarith only [hw,hc,mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr he)]

lemma drop_abs (ht : t.Nonempty) (h : t ⊆ s) (hc : (1-r)*s.card ≤ (t.card:ℝ))
    (hf : ∀ x ∈ s, 0 ≤ f x ∧ f x ≤ 1) : |avg t f - avg s f| ≤ r := by
  have ha := drop_bound (f:=fun x => 1-f x) ht h hc
    (fun x hx => ⟨sub_nonneg.mpr (hf x hx).2,sub_le_self _ (hf x hx).1⟩)
  rw [avg.sub,avg.sub,avg.const ht,avg.const (ht.mono h)] at ha
  exact abs_le.mpr ⟨by linarith only [ha],drop_bound ht h hc hf⟩

lemma all_classes [DecidableEq β] (key : α → β) (hs : s.Nonempty)
    (ha : ∀ x ∈ s, |avg (s.filter fun y => key y = key x) f - u| ≤ r) :
    |avg s f - u| ≤ r := by
  rw [abs_le]
  constructor
  · by_contra! bad
    have hn : u - r > avg s f := by linarith only [bad]
    have he : -(u-r) < avg s (fun x => -f x) := by
      simpa only [avg,sum_neg_distrib,neg_div] using neg_lt_neg hn
    obtain ⟨x,hx,hv⟩ := avg.class_select key hs he
    have hh : -(u-r) < -avg (s.filter fun y => key y = key x) f := by
      simpa only [avg,sum_neg_distrib,neg_div] using hv
    linarith only [hh,(abs_le.mp (ha x hx)).1]
  · by_contra! bad
    obtain ⟨x,hx,hv⟩ := avg.class_select key hs
      (show u+r < avg s f by linarith only [bad])
    linarith only [hv,(abs_le.mp (ha x hx)).2]

end DE
end FourTerm
