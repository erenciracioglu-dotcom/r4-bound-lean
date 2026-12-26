module

public import FourTermBound.DVDCProbes
public import FourTermBound.DVDCPositive

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DC
open DG DI.Sample
variable {I J : Box} {N q : ℕ} {c t ε : ℝ} {f : Pt J.n → ℝ}

variable {x y z : Residue J} {a b : ℕ} {μ : Residue J → ℝ}

variable {H L : ℝ}

open DI DI.Cover
variable {D : ℕ} {g : Residue J → ℝ}

open Grid
variable {u v U φ : Residue J → ℝ} {χ : Residue J → ℂ} {p R A : ℝ}

def Pass (D : ℕ) (t ε : ℝ) (J : Box) (g : Residue J → ℝ) :=
  ∀ U, Probe D t J U →
    av (fun x => (g x-(1+ε))*U x) ≤ exp (-(localCost D t/4))

lemma Admissible.reference (h : Admissible D t J U) (hn : ¬ Profit D c J t f)
    (ha : exp (-(localCost D t/4)) ≤ avg J.sites f) :
    av (fun x => (scaled J f x-(1+8*c))*U x) ≤ exp (-(localCost D t/4)) := by
  obtain ⟨A,V,hA,he⟩ := h
  have hp := (exp_pos _).trans_le ha
  have hb : avg J.sites (fun x => (f x-(1+8*c)*avg J.sites f)*V.test A.F x) <
      exp (-(localCost D t/2)) :=
    lt_of_not_ge (fun h => hn ⟨A,hA,V,h⟩)
  rw [← come_back] at hb
  apply le_of_mul_le_mul_left _ hp
  rw [← av_mul]
  apply le_trans _ (hb.le.trans _)
  · apply av_mono
    intro x
    rw [he,scaled,← mul_assoc,mul_sub,mul_div_cancel₀ _ hp.ne',mul_comm (avg J.sites f)]
  apply le_trans _ (mul_le_mul_of_nonneg_right ha (exp_pos _).le)
  rw [← exp_add]
  exact (congrArg exp (by ring)).le

lemma passes (hg : Family (scaled J f) g) (hn : ¬ Profit D c J t f)
    (ha : exp (-(localCost D t/4)) ≤ avg J.sites f) (he : 8*c ≤ ε) (hc : 0 ≤ c) :
    Pass D t ε J g := by
  intro U hu
  rcases hg with rfl|⟨χ,hχ,i,s,rfl⟩
  · apply le_trans _ (hu.full.reference hn ha)
    exact av_mono fun x => mul_le_mul_of_nonneg_right (by linarith only [he]) (hu.cap.1 x)
  apply le_trans _ ((hu.part hχ i s).reference hn ha)
  apply av_mono
  intro x
  rw [← mul_assoc,masked]
  apply mul_le_mul_of_nonneg_right _ (hu.cap.1 x)
  linarith only [he,hc,mul_le_mul_of_nonneg_left (hχ.mask_bound i s x).2 hc]

lemma Pass.horizontal (h : Pass D t ε J g) (hp : 10 ≤ p)
    (hd : 2*p+1 ≤ fmt D (complexity t) 120 18)
    (hk : 0 ≤ fmt D (complexity t) 8 1) (hb : 4*p ≤ localCost D t) :
    Compared p (1+ε) (exp (-p)) g := by
  intro T ht
  rw [← sub_le_iff_le_add',← av_mul,← av_sub]
  simp_rw [← sub_mul]
  exact (h T (linear_probe ht hp hd hk hb)).trans (exp_monotone (by linarith only [hb]))

end DC
end FourTerm
