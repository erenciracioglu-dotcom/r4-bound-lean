module

public import FourTermBound.DVBoundary

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

variable {I J : Box} {r : ℕ} {A : Fin r → Pt I.n →+ ℝ} {ε : ℝ}

lemma Box.present (I : Box) : I.sites.Nonempty := Finset.card_pos.mp I.card_pos

lemma Box.real_card (I : Box) : 0 < (I.sites.card:ℝ) := by exact_mod_cast I.card_pos

lemma Box.better (I : Box) (f : Pt I.n → ℝ) (c : ℝ) :
    c < avg I.sites f ↔ 0 < ∑ x ∈ I.sites, (f x-c) := by
  rw [avg,lt_div_iff₀ I.real_card,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_comm c,sub_pos]

/-- A restriction with an affine center in the original box. -/
structure LinearCut (I : Box) {r : ℕ} (A : Fin r → Pt I.n →+ ℝ) (ε : ℝ) (J : Box)
    (j : Cut J I) (b : Pt J.n →+ Pt r) : Prop extends SmallShifts I A ε J j.lin b where
  centered : j.base ∈ I.sites

variable {h : Pt J.n →+ Pt I.n} {b : Pt J.n →+ Pt r}

def SmallShifts.cut (s : SmallShifts I A ε J h b) (x : Pt I.n) (hx : x ∈ I.interior ε) :
    Cut J I where
  base := x
  lin := h
  into u hu := Box.translated hx (s.small u hu)
  inj _u hu _v hv e := s.injective hu hv (add_left_cancel e)

theorem SmallShifts.good_center (s : SmallShifts I A ε J h b) (hε : 0 < ε) (he : ε ≤ 1/10)
    (f : Pt I.n → ℝ) {M c : ℝ} (hm : 0 ≤ M) (hc : 0 ≤ c)
    (hf : ∀ x ∈ I.sites, f x ≤ M)
    (ht : c+2*ε*I.n*M < avg I.sites f) :
    ∃ j : Cut J I, LinearCut I A ε J j b ∧ c < avg J.sites (f ∘ j.atPt) := by
  let g := fun x => f x-c
  have cap (x) (hx : x ∈ I.sites) : g x ≤ M :=
    (sub_le_self _ hc).trans (hf x hx)
  rw [avg,lt_div_iff₀ I.real_card] at ht
  have margin : 0 < (∑ x ∈ I.sites, g x) - 2*ε*I.n*I.sites.card*M := by
    unfold g
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
    linarith only [ht]
  have good : 0 < ∑ x ∈ I.interior ε, ∑ v ∈ J.sites, g (x+h v) := by
    rw [sum_comm]
    exact sum_pos (fun v hv => margin.trans_le
      (Box.interior_shift_sum hε.le he (s.small v hv) g hm cap)) J.present
  obtain ⟨x,hx,hg⟩ := sum_pos_select good
  let j := s.cut x hx
  have h₀ := j.into 0 J.origin
  rw [map_zero,add_zero] at h₀
  exact ⟨j,⟨s,h₀⟩,(J.better _ c).mpr hg⟩

/-- DK (2) and the averaging consequence of (3) for the equal-resolution calls used by DV.
Only an upper bound on the score is needed. -/
theorem linear_cut (I : Box) {r : ℕ} (A : Fin r → Pt I.n →+ ℝ)
    {ε : ℝ} (hε : 0 < ε) (he : ε ≤ 1/10)
    (f : Pt I.n → ℝ) {M c : ℝ} (hm : 0 ≤ M) (hc : 0 ≤ c)
    (hf : ∀ x ∈ I.sites, f x ≤ M) (ht : c+2*ε*I.n*M < avg I.sites f) :
    ∃ (J : Box) (j : Cut J I) (b : Pt J.n →+ Pt r),
      LinearCut I A ε J j b ∧ c < avg J.sites (f ∘ j.atPt) := by
  obtain ⟨J,h,b,s⟩ := small_shifts I A hε he
  obtain ⟨j,hj⟩ := s.good_center hε he f hm hc hf ht
  exact ⟨J,j,b,hj⟩

lemma LinearCut.displacement {j : Cut J I} (s : LinearCut I A ε J j b)
    (u : Pt J.n) (hu : u ∈ J.sites) (i : Fin I.n) :
    |(j.atPt u i:ℝ) - j.base i| ≤ ε * I.H i := by
  rw [Cut.atPt,Pi.add_apply,Int.cast_add,add_sub_cancel_left]
  exact s.small u hu i

lemma LinearCut.approx {j : Cut J I} (s : LinearCut I A ε J j b)
    (u : Pt J.n) (hu : u ∈ J.sites) (i : Fin r) :
    |A i (j.atPt u) - A i j.base - b u i| ≤ ε := by
  rw [Cut.atPt,map_add,add_sub_cancel_left]
  exact s.approximates u hu i

end FourTerm
