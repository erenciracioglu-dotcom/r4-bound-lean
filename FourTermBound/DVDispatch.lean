module

public import FourTermBound.DVForecast
public import FourTermBound.DVDK

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


attribute [local irreducible] K E B

variable {p C : ℕ} {s : State} {c δ : ℝ}

structure Frozen (p : ℕ) (s : State) {L : Box} (j : Cut L s.I) : Prop where
  n : L.n ≤ s.I.n
  dim : 0 < L.n
  long : L.Long (K p ^ 10)
  size : K p ^ 14 ≤ L.volume
  cost : s.I.volume - (p:ℝ)^190*K p^10 ≤ L.volume
  score : Score L (s.f ∘ j.atPt) (pullList s.C j) s.w ((1+gap p)*s.w) s.g

lemma positive_K (hp : 100 ≤ p) : 0 < K p := by
  have h : (100:ℝ) ≤ K p := K_big hp
  linarith only [h]

theorem freeze_ready (hp : 100 ≤ p) (v : Valid p s) (r : Room p s) :
    ∃ (L : Box) (j : Cut L s.I), Frozen p s j := by
  let a := K p ^ 10
  let S := s.I.keep a
  let L := s.I.part S
  have hk := positive_K hp
  have ha : 0 ≤ a := (pow_pos hk 10).le
  have hn : (s.I.n:ℝ) ≤ (p:ℝ)^190 := by
    exact_mod_cast r.n.trans (npow hp (by decide : 187 ≤ 190))
  have h₁ : s.I.volume - (p:ℝ)^190*a ≤ L.volume :=
    (sub_le_sub_left (mul_le_mul_of_nonneg_right hn ha) _).trans (s.I.keep_volume a ha)
  have h₂ : K p ^ 14 ≤ L.volume := (le_sub_iff_add_le.mpr r.size).trans h₁
  have h₃ : 0 < L.volume := (pow_pos hk 14).trans_le h₂
  obtain ⟨j,hj⟩ := v.score.freeze S
  exact ⟨L,j,s.I.part_n S,L.dim_of_volume h₃,s.I.keep_long a,h₂,h₁,hj⟩

variable {L I : Box} {j : Cut L s.I}

theorem Frozen.input (h : Frozen p s j) (v : Valid p s) (r : Room p s)
    (a : Large p C c δ) :
    DKInput C (budget p s.w) (K p) (gap p) (c/20) s.w s.g L
      (s.f ∘ j.atPt) (pullList s.C j) := by
  have hp := a.large
  have hb := budget_ge p s.w
  have pb := (p_le_B hp).trans hb
  have h₁ : exp (-budget p s.w) ≤ exp (-B p) := exp_monotone (neg_le_neg hb)
  have h₂ : exp (-budget p s.w) ≤ exp (-(p:ℝ)/4) :=
    exp_monotone (by linarith only [pb,param_large hp])
  have h₃ : 1 ≤ budget p s.w := by linarith only [pb,param_large hp]
  have hd : ((L.n+s.d:ℕ):ℝ) ≤ (p:ℝ)^190 := by
    exact_mod_cast intermediate hp (h.n.trans r.n) r.d
  exact ⟨(Nat.cast_le.mpr a.constant).trans pb,h.dim,hd.trans ((p_pow_B hp (by decide)).trans hb),
    width_exp hp v.width,v.narrow,h₁.trans (gap_exp hp).1,(gap_exp hp).2,
    h₂.trans a.disc,by linarith only [a.small],h₂.trans ((le_log_iff_exp_le v.target).mp r.g),
    v.below.le,late_prep hp h₃ (budget_small hp r.w h₃),h.long,h.size,
    (j.sparse v.sparse).bounds,h.score⟩

/-- Actual prepared inputs to DN, including the uniform forecasts needed after DN. -/
structure Call (p C : ℕ) (δ w t : ℝ) (I : Box) (f : Pt I.n → ℝ) {d : ℕ}
    (U : Fiber I d) : Prop where
  dim : 0 < I.n
  width : 0 < w
  narrow : w ≤ 1/100
  target : 0 < t
  below : t ≤ 1
  long : I.Long (K p ^ 10)
  sparse : Sparse I f
  ranked : Ranked U (exp (K p))
  score : Score I f U.centered (inner (gap p) w) (outer (gap p) w) t
  forecast : Forecast p C I.n d t δ
  late : Later p w

theorem Frozen.call (h : Frozen p s j) (v : Valid p s) (r : Room p s)
    (a : Large p C c δ) {k : Cut I L} {U : Fiber I s.d}
    (q : DKResult (K p) (gap p) (c/20) s.w s.g L (s.f ∘ j.atPt) k U) :
    Call p C δ s.w (target c s.g) I ((s.f ∘ j.atPt) ∘ k.atPt) U := by
  have hn := q.count.trans (intermediate a.large (h.n.trans r.n) r.d)
  obtain ⟨ht,ht'⟩ := a.target_bounds v.target v.below r.g
  exact ⟨q.dim,v.width,v.narrow,(exp_pos _).trans_le ht,ht'.le,q.long,
    k.sparse (j.sparse v.sparse),q.rank,q.score,a.forecast hn r.d ht,
    later a.large v.width v.narrow r.w⟩

end FourTerm
