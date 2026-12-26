module

public import FourTermBound.DVDEMultiple
public import FourTermBound.DVDECancel
public import FourTermBound.DVSlowAt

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

open DH Smoothing
variable {G : Law d 1} {E A K p e f M N : Vec d}

def ModSmall (q : ℕ) (r u : ℝ) := ∃ v : ℝ, Times q v ∧ |u-v| ≤ r

lemma ModSmall.grow (h : ModSmall q r u) (hr : r ≤ L) : ModSmall q L u := by
  obtain ⟨v,hv,he⟩ := h
  exact ⟨v,hv,he.trans hr⟩

lemma Times.exact (h : Times q u) : ModSmall q 0 u := ⟨u,h,by simp⟩

lemma ModSmall.small (q : ℕ) (h : |u| ≤ r) : ModSmall q r u :=
  ⟨0,.zero _,by simpa only [sub_zero] using h⟩

lemma ModSmall.add (hu : ModSmall q a u) (hv : ModSmall q b v) :
    ModSmall q (a+b) (u+v) := by
  obtain ⟨z,hz,he⟩ := hu
  obtain ⟨w,hw,hf⟩ := hv
  refine ⟨z+w,hz.add hw,?_⟩
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add he hf)

lemma ModSmall.strip (h : ModSmall 1 r u) : ‖wave u - 1‖ ≤ 8*r := by
  obtain ⟨v,⟨z,rfl⟩,he⟩ := h
  rw [Nat.cast_one,one_mul] at he
  simpa only [wave.integer] using (wave.variation u (z:ℝ)).trans
    (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 8))

lemma chart_estimate (hg : LowLaw G b) (hr : 0 ≤ r) (ha : 0 ≤ a)
    (h₁ : G.cross K M 0 = 0) (h₂ : G.cross f K 0 = 0) (h₃ : G.cross f M 0 = 0)
    (hM : Whole (q*D) M) (hN : Whole (q*D) N)
    (hA : HasDen D A) (hA' : HasDen D (A+N)) (hp : HasDen D p)
    (he : Bounded (E+e) a) (hu : Bounded ((E+K+A-p)-E) a)
    (hf : Bounded f r) (hd : Bounded (e+f) r) :
    ModSmall q (2*exp b*a*r)
      (adjust G (E+e) (K+M+f) (A+N) (p+(M+N)) - adjust G E K A p) := by
  rw [cancel h₁ h₂ h₃]
  refine ⟨_,((hM.cross G hA').add ((hM.add hN).cross G hA)).sub ((hM.add hN).cross G hp),?_⟩
  rw [add_sub_cancel_right]
  apply (abs_add_le _ _).trans
  linarith only [hg _ _ a r ha hr he hf 0,hg _ _ r a hr ha hd hu 0]

end DE
end FourTerm
