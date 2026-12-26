module

public import FourTermBound.DVSiteFactors
public import FourTermBound.DVModeSize
public import FourTermBound.DVCoeffFactor

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DM
variable {κ : Type} [Fintype κ] [DecidableEq κ] {I : Box} {b : ℝ}
  {S : Fin I.n → κ → Finset ℤ}
variable {k : ℝ} {d D : ℕ} {U : Fiber I d} {r : Pt d} {a c : κ → ℤ}
variable {F : Panel I.n κ → ℂ}

open DK Grid
variable {o : κ} {R : κ → κ → Pt d}
variable {w : κ → ℤ} {Z : κ → κ → Vec d}
variable {ι : Type}

/-- DM (1) for an arbitrary finite family of observations given integral
forms whose zero sets cover that family. An arbitrary panel may be
added before evaluation, as needed for a mixture of translated boxes. -/
theorem screened (hb : 100 ≤ b) (hn : (I.n:ℝ) ≤ b) (hs : Rows I S b)
    (hD : 0 < D) (hd : (D:ℝ) ≤ exp b) (hk : b^4 ≤ k) (hi : I.Long k)
    (h : Ranked U (exp k)) (hR : ∀ s t, smallRow (R s t) (exp b))
    (hz : ∃ z, U.W.mem z ∧ rowValue (contract R a c) z ≠ 0)
    (ha : ∀ t, |(a t:ℝ)| ≤ exp b) (hc : ∀ t, |(c t:ℝ)| ≤ exp b)
    (o : κ) (s : Finset ι) (u : ι → κ → ℤ) (g : ι → Pt I.n → ℂ)
    (L : Panel I.n κ →+ ℝ) (l : ℝ) (Y : Panel I.n κ)
    (hg : ∀ t ∈ s, ∀ x, ‖g t x‖ ≤ 1)
    (hu : ∀ t ∈ s, dotInt a (u t) = 0 ∨ dotInt c (u t) = 0) :
    ‖cavg (avg.rectangle S) (fun X => observation s u g L l Y X *
      character R D (polar o U (X+Y)))‖ ≤ exp (-b) :=
  two_shifts hb hn hs hD hd hk hi h (contract_size hb hk hs hR ha hc) hz ha hc
    (fun X => observation_bound s u g L l Y X hg) (observation_split s u g L l Y hg hu)
    ((pair_delta o U R D a c).offset Y)

omit [Fintype κ] in
lemma unit_bound (s t : κ) : |(unitAt s t:ℝ)| ≤ 1 := by
  unfold unitAt
  split <;> norm_num

omit [Fintype κ] in
lemma vanish_bound (hb : 100 ≤ b) (hw : ∀ t, |(w t:ℝ)| ≤ exp b/2) (s t : κ) :
    |(vanishAt o w s t:ℝ)| ≤ exp b := by
  rw [vanishAt,Int.cast_sub,Int.cast_mul]
  apply (abs_sub _ _).trans
  rw [abs_mul]
  have ht := mul_le_of_le_one_right (abs_nonneg (w s:ℝ)) (unit_bound o t)
  linarith only [ht,hw s,hb,add_one_le_exp b,unit_bound s t]

/-- One observed site, or no observation when w=0. A mode is removed
as soon as it is nonconstant on the real kernel of evaluation. Here
Z ranges over symmetric W-valued matrices, in the polar convention. -/
theorem non_site (hb : 100 ≤ b) (hn : (I.n:ℝ) ≤ b) (hs : Rows I S b)
    (hD : 0 < D) (hd : (D:ℝ) ≤ exp b) (hk : b^4 ≤ k) (hi : I.Long k)
    (h : Ranked U (exp k)) (hR : ∀ s t, smallRow (R s t) (exp b))
    (hw : w o = 1 ∨ w = 0) (hu : ∀ t, |(w t:ℝ)| ≤ exp b/2)
    (hW : ∀ s t, U.W.mem (Z s t)) (hz : ∀ s t, Z s t = Z t s)
    (hr : readAt Z w = 0) (he : pair R Z ≠ 0)
    (g : Pt I.n → ℂ) (hg : ∀ x, ‖g x‖ ≤ 1)
    (L : Panel I.n κ →+ ℝ) (l : ℝ) (Y : Panel I.n κ) :
    ‖cavg (avg.rectangle S) (fun X => wave (L X+l) * g (mulPt (X+Y) w) *
      character R D (polar o U (X+Y)))‖ ≤ exp (-b) := by
  obtain ⟨s,t,hz'⟩ := factor R o hW hz hr he
  have hc (j : κ) : |(unitAt t j:ℝ)| ≤ exp b :=
    (unit_bound _ _).trans (one_le_exp (by linarith only [hb]))
  have hx := screened hb hn hs hD hd hk hi h hR hz' (vanish_bound hb hu s) hc o
    ({()} : Finset Unit) (fun _ => w) (fun _ => g) L l Y (fun _ _ => hg)
    (fun _ _ => Or.inl (dot_vanish s hw))
  simpa only [observation,prod_singleton] using hx

end DM
end FourTerm
