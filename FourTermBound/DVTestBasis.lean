module

public import FourTermBound.DVTestVariation

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DI.Cover
variable {d k n : ℕ} {R b r : ℝ} {F : Test d k}

variable {G : Law d k} {x y z : Point d k}

variable (hR : 100 ≤ R)

def normalized (G : Law d k) (hR : 100 ≤ R) (z : ↥(centers d k R)) : Test d k where
  G := G
  F a b := basis G R z (a,b)
  cap _ _ := basis_range hR z.property
  invariant a b u v := same_weight G R z (a,b) u v

lemma center_read (G : Law d k) (z : ↥(centers d k R)) (x : Point d k) :
    (normalized G hR z).read x = basis G R z x := rfl

structure Eligible (G : Law d k) (R : ℝ) : Prop where
  hd : (d:ℝ) ≤ R
  hk : (k:ℝ) ≤ R
  hc : ∀ i j l, |(G.Ω i j l:ℝ)| ≤ exp R

lemma eligible (hf : Data F R) : Eligible F.G R := ⟨hf.horiz,hf.central,hf.coeff⟩

lemma allowed (hg : Eligible G R) (z : ↥(centers d k R)) :
    Data (normalized G hR z) (R^5) := by
  have hl : R ≤ R^5 := le_self_pow₀ (by linarith only [hR]) (by decide)
  refine ⟨by linarith only [hl,hR],hg.hd.trans hl,hg.hk.trans hl,
    fun i j l => (hg.hc _ _ _).trans (exp_monotone hl),?_⟩
  intro a b c w r hr ha hb hc hw hu hv
  exact basis_lip (x:=(a,c)) (y:=(b,w)) (G:=G) hR hg.hd hg.hk z.property hr
    (lip hr ha hb hc hw hu hv)

include hR in
lemma approximate (hf : Data F R) (x : Point d k) :
    |F.read x - ∑ z ∈ centers d k R, F.read z * basis F.G R z x| ≤ 2*error R := by
  have he : F.read x - ∑ z ∈ centers d k R, F.read z * basis F.G R z x =
      ∑ z ∈ centers d k R, (F.read x-F.read z) * basis F.G R z x := by
    simp only [sub_mul,sum_sub_distrib,← mul_sum,unit_sum hR,mul_one]
  rw [he]
  apply (abs_sum_le_sum_abs _ _).trans
  have hu : (∑ z ∈ centers d k R, 2*error R * basis F.G R z x) = 2*error R := by
    rw [← mul_sum,unit_sum hR,mul_one]
  apply le_trans _ hu.le
  apply sum_le_sum
  intro z hz
  have hh := (basis_range (G:=F.G) (x:=x) hR hz).1
  rw [abs_mul,abs_of_nonneg hh]
  by_cases hv : basis F.G R z x = 0
  · simp only [hv,mul_zero,le_refl]
  exact mul_le_mul_of_nonneg_right ((dominates rfl hf _ _).trans (close_weight hv)) hh

end DI.Cover
end FourTerm
