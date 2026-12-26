module

public import FourTermBound.DVRetain

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DK
open Grid
variable {I J : Box} {d : ℕ} {S : Frame d} {U : Fiber I d} {f : Pt I.n → ℝ}
    {k w t g : ℝ}

lemma reward_cap (h : ∀ x ∈ I.sites, 0 ≤ f x ∧ f x ≤ 1) (hg : 0 ≤ g)
    (x) (hx : x ∈ I.sites) : reward f U.centered w t g x ≤ 1 := by
  apply le_trans (sub_le_self _ _)
  · split
    · exact (h x hx).2
    · exact zero_le_one
  · split <;> first | exact hg | exact le_rfl

theorem rank_failure (hk : 100 ≤ k) (hd : (d:ℝ) ≤ k) (hn : (I.n:ℝ)+S.free.card ≤ k)
    (hs : Supported S U k) (hi : I.Long (k^10))
    (hf : ∀ x ∈ I.sites, 0 ≤ f x ∧ f x ≤ 1) (hg : 0 ≤ g)
    (ha : margin k S.free.card < avg I.sites (reward f U.centered w t g))
    (hnr : ¬ Ranked U (exp k)) :
    ∃ (T : Frame d) (J : Box) (j : Cut J I) (V : Fiber J d),
      T.free.card + 1 = S.free.card ∧ J.n ≤ I.n+1 ∧ I.volume-k^12 ≤ J.volume ∧
      J.Long (k^10) ∧ Supported T V k ∧
      margin k T.free.card < avg J.sites (reward (f ∘ j.atPt) V.centered
        (w+exp (-k)) (t-exp (-k)) g) := by
  obtain ⟨b,hb,hz,hb'⟩ := hs.stop hnr
  obtain ⟨T,v,q,hq⟩ := reduce_row (by linarith only [hk]) hd hs.good hb hz
  obtain ⟨p,A,hA⟩ := extract_approx (exp_pos _).le hb'
  have hl := prep_stride hk hA.pos hq.nonzero hA.bound hq.height
  have hh := prep_side hk hi (Nat.mul_pos hA.pos (Int.natAbs_pos.mpr hq.nonzero)) hl
  have hn' : (I.n:ℝ)+1 ≤ k := by
    rw [← hq.drop,Nat.cast_succ] at hn
    linarith only [hn,Nat.cast_nonneg (α:=ℝ) T.free.card]
  have hn₀ : (I.n:ℝ) ≤ k := by linarith only [hn']
  rw [← hq.drop] at ha
  obtain ⟨L,l,y,hl₁,hl₂,hl₃,hl₄⟩ := phase_cut hA hq.nonzero hh
    (show 0 < stepWidth k from exp_pos _) (step_small hk) (margin_pos k T.free.card).le
    (reward_cap hf hg) ((step_margin hk hn₀ _).trans_lt ha)
  obtain ⟨W,hW,hW'⟩ := hq.restrict hs l y hl₄
  have ha' : margin k T.free.card < avg L.sites
      (reward (f ∘ l.atPt) W.centered (w+exp (-k)) (t-exp (-k)) g) := by
    apply hl₃.trans_le
    apply avg.mono
    intro x hx
    rw [Function.comp_apply,← reward_pull]
    have he := step_error hk hn₀
    exact reward_move (hf _ (l.into _ hx)).1 hg (hW' x hx) (add_le_add le_rfl he)
      (by linarith only [he])
  obtain ⟨J,j,V,h₁,h₂,h₃,h₄,h₅⟩ := retain hW ha'
  refine ⟨T,J,l.comp j,V,hq.drop,h₁.trans hl₁,?_,h₃,h₄,?_⟩
  · linarith only [hl₂,h₂,step_volume hk hn' hl₁ hl]
  · simpa only [Function.comp_def,Cut.comp_at] using h₅

end DK
end FourTerm
