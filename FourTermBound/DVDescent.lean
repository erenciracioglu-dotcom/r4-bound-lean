module

public import FourTermBound.DVRankFailure

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DK
open Grid
variable {I : Box} {d : ℕ} {S : Frame d} {U : Fiber I d} {f : Pt I.n → ℝ}
    {k w t g : ℝ}

theorem descend {I : Box} {S : Frame d} {U : Fiber I d} {f : Pt I.n → ℝ} {w t : ℝ}
    (hk : 100 ≤ k) (hd : (d:ℝ) ≤ k) (hn : (I.n:ℝ)+S.free.card ≤ k)
    (hs : Supported S U k) (hi : I.Long (k^10))
    (hf : ∀ x ∈ I.sites, 0 ≤ f x ∧ f x ≤ 1) (hg : 0 ≤ g)
    (ha : margin k S.free.card < avg I.sites (reward f U.centered w t g)) :
    ∃ (J : Box) (j : Cut J I) (V : Fiber J d),
      J.n ≤ I.n+S.free.card ∧ I.volume-S.free.card*k^12 ≤ J.volume ∧
      J.Long (k^10) ∧ Ranked V (exp k) ∧
      Score J (f ∘ j.atPt) V.centered (w+S.free.card*exp (-k)) (t-S.free.card*exp (-k)) g := by
  by_cases hnr : Ranked U (exp k)
  · have hp : Score I f U.centered w t g :=
      (avg.pos_iff I.present).mp ((margin_pos _ _).trans ha)
    refine ⟨I,idCut I,U,Nat.le_add_right _ _,sub_le_self _ (by positivity),hi,hnr,?_⟩
    simp only [Function.comp_def,idCut_at]
    exact hp.relax (fun i h => (hf i h).1) hg (le_add_of_nonneg_right (by positivity))
      (sub_le_self _ (by positivity)) le_rfl
  obtain ⟨T,L,l,W,h₁,h₂,h₃,h₄,h₅,h₆⟩ := rank_failure hk hd hn hs hi hf hg ha hnr
  have hl : (L.n:ℝ)+T.free.card ≤ k := by
    rw [← h₁,Nat.cast_succ] at hn
    linarith only [hn,(by exact_mod_cast h₂ : (L.n:ℝ) ≤ (I.n:ℝ)+1)]
  obtain ⟨J,j,V,h₇,h₈,h₉,h₁₀,h₁₁⟩ := descend (I:=L) (S:=T) (U:=W) (w:=w+exp (-k)) (t:=t-exp (-k)) hk hd hl h₅ h₄
    (f:=f ∘ l.atPt) (fun y hy => hf _ (l.into y hy)) hg h₆
  refine ⟨J,l.comp j,V,by omega,?_,h₉,h₁₀,?_⟩
  · rw [← h₁,Nat.cast_succ]
    linarith only [h₃,h₈]
  · rw [← h₁,Nat.cast_succ,
      show w+((T.free.card:ℝ)+1)*exp (-k) = w+exp (-k)+T.free.card*exp (-k) by ring,
      show t-((T.free.card:ℝ)+1)*exp (-k) = t-exp (-k)-T.free.card*exp (-k) by ring]
    simpa only [Function.comp_def,Cut.comp_at] using h₁₁
termination_by S.free.card
decreasing_by omega

theorem rank_after_discount (hk : 100 ≤ k) (hn : (I.n:ℝ)+d ≤ k)
    (hi : I.Long (k^10)) (hv : k^14 ≤ I.volume)
    (hf : ∀ x ∈ I.sites, 0 ≤ f x ∧ f x ≤ 1) (hg : 0 ≤ g)
    {A : Fin d → Quad I.n} (ha : margin k d < avg I.sites (reward f A w t g)) :
    ∃ (J : Box) (j : Cut J I) (V : Fiber J d),
      0 < J.n ∧ J.n ≤ I.n+d ∧ I.volume-k^13 ≤ J.volume ∧
      J.Long (k^10) ∧ Ranked V (exp k) ∧
      Score J (f ∘ j.atPt) V.centered (w+d*exp (-k)) (t-d*exp (-k)) g := by
  have he : (Frame.start d).free.card = d := by simp [Frame.start]
  have hd : (d:ℝ) ≤ k := by linarith only [hn,Nat.cast_nonneg (α:=ℝ) I.n]
  obtain ⟨J,j,V,h₁,h₂,h₃,h₄,h₅⟩ := descend hk hd (S:=Frame.start d) (by rwa [he])
    (Supported.start A (by linarith only [hk])) hi hf hg
    (w:=w) (t:=t) (by rwa [he,Fiber.full_center])
  rw [he] at h₁ h₂ h₅
  have h₀ : (d:ℝ)*k^12 ≤ k^13 := by
    rw [show (13:ℕ) = 12+1 from rfl,pow_succ' k 12]
    exact mul_le_mul_of_nonneg_right hd (by positivity)
  have h : I.volume-k^13 ≤ J.volume := (sub_le_sub_left h₀ _).trans h₂
  have hp := pow_lt_pow_right₀ (show 1 < k by linarith only [hk]) (by decide : 13 < 14)
  exact ⟨J,j,V,J.dim_of_volume ((sub_pos.mpr (hp.trans_le hv)).trans_le h),h₁,h,h₃,h₄,h₅⟩

end DK
end FourTerm
