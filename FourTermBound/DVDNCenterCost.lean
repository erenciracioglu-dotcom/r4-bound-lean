module

public import FourTermBound.DVDNBoundary
public import FourTermBound.DVDNRelative

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DN
variable {p d C : ℕ} {w t c δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

variable {n a l m : ℕ} {b : ℝ}

open DT

variable {A : Chart p w U}

lemma edge_relative (call : Call p C δ w t I f U) :
    avg I.sites (core p w U f) - avg I.sites (central p I (core p w U f)) ≤
      4*slack p*share p w U := by
  have h₀ : 0 ≤ share p w U := (exp_pos _).le.trans (share_lower call)
  have h₁ : overhead p I.n ≤ slack p := overhead_small call
  have h₂ := mul_le_mul_of_nonneg_right h₁ h₀
  have h₃ := mul_nonneg (overhead_pos p I.n) h₀
  unfold overhead at h₂ h₃
  apply (boundary call).trans
  linarith only [h₂,h₃,relative_spatial call]

lemma margin {x s u v : ℝ} (hx : 0 < x) (hs : 0 ≤ s)
    (ht : 0 < t) (ht' : t ≤ 1) (hd : δ ≤ 1/2) (hd' : 0 < δ)
    (hc : 100*s ≤ δ*t/8)
    (hu : t*x < u+5*s*x) (hv : v ≤ (1+2*s)*x) :
    (1-δ/4)*t*v < u := by
  have hq : 0 ≤ (1-δ/4)*t := mul_nonneg (by linarith only [hd]) ht.le
  have hm : (1-δ/4)*t ≤ 1 :=
    (mul_le_of_le_one_left ht.le (by linarith only [hd'])).trans ht'
  have he := mul_le_mul_of_nonneg_left hv hq
  have hf := mul_le_mul_of_nonneg_right hm (mul_nonneg hs hx.le)
  linarith only [he,hf,hu,mul_le_mul_of_nonneg_right hc hx.le,mul_nonneg hs hx.le]

lemma mixed_margin (A : Chart p w U) (call : Call p C δ w t I f U)
    (hδ : 0 < δ) (hd : δ ≤ 1/2) {x y : ℝ}
    (hx : |x-A.baseMean call (core p w U f)| ≤ exp (-(P p^6)))
    (hy : |y-A.baseMean call (region p w U)| ≤ exp (-(P p^6))) :
    (1-δ/4)*t*y < x := by
  have hn : 0 < share p w U := (exp_pos _).trans_le (share_lower call)
  have hm := relative_fiber call
  apply margin hn (slack_pos p).le call.target call.below hd hδ (slack_budget call)
  · have hh := (A.base_bounds call (g:=core p w U f) fun i hi => (core_range call i hi).1).1
    linarith only [(abs_le.mp hx).1,hh,score_region call,edge_relative call,hm]
  · have hh := (A.base_bounds call (g:=region p w U) fun i _ => (region_range _ _ _ i).1).2
    change A.baseMean call _ ≤ (1+overhead p I.n)*share p w U at hh
    have h₀ : overhead p I.n ≤ slack p := overhead_small call
    linarith only [(abs_le.mp hy).2,hh,hm,mul_le_mul_of_nonneg_right h₀ hn.le]

end DN
end FourTerm
