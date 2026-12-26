module

public import FourTermBound.DVGrowth
public import FourTermBound.DVCosts
public import FourTermBound.DVDimension

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


structure State where
  I : Box
  f : Pt I.n → ℝ
  d : ℕ
  C : Fin d → Quad I.n
  w : ℝ
  g : ℝ

structure Valid (p : ℕ) (s : State) : Prop where
  dim : 0 < s.I.n
  sparse : Sparse s.I s.f
  width : 0 < s.w
  narrow : s.w ≤ 1/100
  target : 0 < s.g
  score : Score s.I s.f s.C s.w ((1+gap p)*s.w) s.g

/-- Resources before cutting short sides. -/
structure Room (p : ℕ) (s : State) : Prop where
  n : s.I.n ≤ p^187
  d : s.d ≤ p^12
  w : budget p s.w ≤ B p ^ 120000
  g : -(p:ℝ)/4 ≤ log s.g
  size : K p ^ 14 + (p:ℝ)^190 * K p ^ 10 ≤ s.I.volume

/-- The combined quantitative conclusion of DV §1, through (5). -/
def Advance (p : ℕ) (c : ℝ) (s t : State) : Prop :=
  ∃ (d₀ k₀ u : ℕ) (j : Cut t.I s.I),
     d₀ ≤ p^140 ∧ k₀ ≤ p^10 ∧ u ≤ s.d * (2*p^160+1) ∧
     t.d = s.d+k₀ ∧ 0 < t.I.n ∧ t.I.n ≤ s.I.n+s.d+d₀+k₀*u ∧
     t.f = s.f ∘ j.atPt ∧ t.g = growth c s.g t.d p ∧
     s.w * exp (-widthCost p) ≤ t.w ∧ t.w ≤ s.w ∧
     s.I.volume - loss p ≤ t.I.volume ∧
     Score t.I t.f t.C t.w ((1+gap p)*t.w) t.g

/-- This is an explicit hypothesis of the first checkpoint. -/
def Improvement (p : ℕ) (c : ℝ) : Prop :=
  ∀ s : State, Valid p s → Room p s → ∃ t : State, Advance p c s t

/-- Bounds after i steps. All size comparisons use natural logarithms. -/
structure Track (p : ℕ) (c : ℝ) (i : ℕ) (s : State) extends Valid p s where
  n : s.I.n ≤ 1 + i * p^184
  d : s.d ≤ i * p^10
  w : -log s.w ≤ log 100 + (i:ℝ) * widthCost p
  g : -(p:ℝ)/4 + (i:ℝ) * log (1+c/2) ≤ log s.g
  size : (p:ℝ)^J - (i:ℝ) * loss p ≤ s.I.volume

variable {p i : ℕ} {c : ℝ} {s t : State}

lemma Valid.below (hv : Valid p s) : s.g < 1 := by
  have h : 0 ≤ gap p := by unfold gap; positivity
  exact hv.score.lt_one hv.sparse (by nlinarith only [mul_nonneg h hv.width.le])

lemma Track.room (h : Track p c i s) (hr : Ready p c) (hi : i ≤ p^2) : Room p s := by
  refine ⟨spatial hr.large h.n hi, constraints h.d hi, width_upper hr.large hi h.width h.w, ?_,?_⟩
  · have hl : 0 ≤ log (1+c/2) := log_nonneg (by linarith only [hr.pos])
    exact (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg i) hl)).trans h.g
  · exact le_trans (le_sub_iff_add_le.mpr (reserve hr.large hi)) h.size

lemma Track.next (h : Track p c i s) (hr : Ready p c) (hi : i+1 ≤ p^2)
    (ha : Advance p c s t) : Track p c (i+1) t := by
  obtain ⟨d₀,k₀,u,j,hx,hy,hu,hd,hnt,hn,hf,hg,hlo,hhi,hsize,hscore⟩ := ha
  have db : t.d ≤ (i+1)*p^10 := by rw [hd,add_mul,one_mul]; exact Nat.add_le_add h.d hy
  have dh := constraints db hi
  have inc : (1+c/2)*s.g ≤ t.g := by
    rw [hg]
    exact hr.increase dh h.target
  have hc := hr.pos
  have ht : 0 < t.g := lt_of_lt_of_le (mul_pos (by positivity) h.target) inc
  have hw := mul_pos h.width (exp_pos (-widthCost p))
  have hlo' := Real.log_le_log hw hlo
  rw [log_mul h.width.ne' (exp_pos _).ne', log_exp] at hlo'
  have hi' := Real.log_le_log (mul_pos (by positivity) h.target) inc
  rw [log_mul (by positivity) h.target.ne'] at hi'
  refine ⟨⟨hnt, hf.symm ▸ j.sparse h.sparse, hw.trans_le hlo, hhi.trans h.narrow,
              ht, hscore⟩, ?_, db, ?_, ?_, ?_⟩
  · have hm := spatial_growth hr.large (constraints h.d (by omega)) hu hx hy
    have h₀ := h.n
    rw [add_mul,one_mul]
    omega
  · rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    linarith only [h.w,hlo']
  · rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    linarith only [h.g,hi']
  · rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    linarith only [h.size,hsize]

end FourTerm
