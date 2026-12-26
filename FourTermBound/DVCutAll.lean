module

public import FourTermBound.DVJointScore

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing
attribute [local irreducible] B E K P

variable {p C d m n d₀ k₀ u : ℕ} {w t δ : ℝ} {I : Box} {f : Pt I.n → ℝ} {U : Fiber I d}
  {F : Test d₀ k₀}

def cutError (d n : ℕ) (x y : ℝ) := testLoss d n x (rawCap y) (cutScale y)

lemma cutError_nonneg {x y : ℝ} : 0 ≤ cutError d n x y := by
  unfold cutError testLoss horizontalCost cutScale rawCap
  positivity

theorem Call.cut_all (h : Call p C δ w t I f U) (hu : u ≤ d*(2*pairs p+1))
    (hn : n ≤ u) (hF : Data F (B p)) (G : Joint I.n n d₀ k₀)
    (r : Pt I.n) (hm : 0 < m) (hl : log m ≤ B p^250) (a : Pt I.n → ℝ)
    (ha : ∀ x ∈ I.sites, a x ≤ rawCap (P p)) (hs : ∀ x ∈ I.sites, ¬Matches m x r → a x ≤ 0)
    (ht : exp (-P p) < avg I.sites a) :
    ∃ (J : Box) (j : Cut J I) (y₀ : Vec I.n) (A : Orbit n d₀ k₀) (Z : Fin k₀ → Quad J.n),
      0 < J.n ∧ J.n ≤ I.n+d₀+k₀*u ∧ I.volume - P p^30 ≤ J.volume ∧
      (∀ x ∈ J.sites, ∀ i, |normalized I (j.atPt x) i-y₀ i| ≤ localRadius (B p)) ∧
      (∀ x, Matches m (j.atPt x) r) ∧
      cutError d₀ n (B p) (P p)*rawCap (P p) < avg J.sites (a ∘ j.atPt) ∧
      ∀ x ∈ J.sites, ∀ z, Bounded (asReal z) (rawCap (P p)) → ∀ b,
        |G.atXY F (j.atPt x) z b - A.translate F z (value Z x+b)| ≤ cutError d₀ n (B p) (P p) := by
  have hh := h.side hm hl
  let L := Stride.box I m r
  let l : Cut L I := Stride.cut r hm hh
  have ht' := Stride.preserve r hm hh (exp_pos _).le hs ht
  have hx := h.forecast.large
  have hy := hx.trans h.B_P
  have hc : 0 ≤ rawCap (P p) := (exp_pos _).le
  have he : 0 < cutScale (P p) := exp_pos _
  have hb := (Nat.cast_le.mpr hn).trans (h.u_bound hu)
  have hc' := cut_margin hy (h.dimension.trans h.B_P) (hF.horiz.trans h.B_P)
  obtain ⟨J,j,x₀,A,Z,N,_,h₁,h₂,h₃,h₄,h₅,h₆⟩ := two_cuts (G.pull l) hF hc he
    (cutScale_small hy) (a ∘ l.atPt) hc (show 0 ≤ afterMargin (P p) from (exp_pos _).le)
    (fun x hx => ha _ (l.into x hx)) (hc'.trans ht')
  obtain ⟨hd,hd'⟩ := cut_dims hx h.P_scale h.dimension hF.horiz hF.central hb h₁
  have hL : I.volume - P p^23 ≤ L.volume :=
    (sub_le_sub_left (h.stride_loss hm hl) _).trans (Stride.loss r hm hh)
  have hJ : I.volume - P p^30 ≤ J.volume := by
    change L.volume - shiftLoss (I.n+d₀) (cutScale (P p)) -
      shiftLoss (N+k₀*n) (cutScale (P p)) ≤ J.volume at h₃
    linarith only [hL,h₃,cut_cost hy hd,cut_cost hy hd',
      power_step hy (by decide : 23 < 30),pow_nonneg (by linarith only [hy] : 0 ≤ P p) 23]
  have hr := raw_loss hy (hF.horiz.trans h.B_P) (hb.trans h.B_P) h.B_P hc le_rfl
  refine ⟨J,l.comp j,normalized I (l.atPt x₀),A,Z,J.dim_of_volume
    ((sub_pos.mpr h.volume).trans_le hJ),h₂.trans (Nat.add_le_add h₁ (Nat.mul_le_mul_left _ hn)),
    hJ,?_,?_,?_,?_⟩
  · intro x hx i
    have hi : 0 < (I.H i:ℝ) := by exact_mod_cast I.pos i
    rw [Cut.comp_at,normalized,normalized,← sub_div,abs_div,abs_of_pos hi]
    exact ((div_le_iff₀ hi).mpr (Stride.displacement r hm hh he.le (h₄ x hx) i)).trans h.radius
  · intro x
    rw [Cut.comp_at]
    exact Stride.residue r hm hh _
  · apply lt_of_le_of_lt hr
    simpa only [Function.comp_def,Cut.comp_at] using h₅
  · intro x hx z hz b
    rw [Cut.comp_at]
    exact h₆ x hx z hz b

end FourTerm
