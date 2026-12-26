module

public import FourTermBound.DVCommonInput
public import FourTermBound.DVRowCheck

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DI.Sample DN DN.Menu DN.Parts DQ
namespace DH
variable {I J : Box} {m n d k q M N D : ℕ} {b H r c : ℝ}
    {F : Test d k} {A : DI.Item} {P : DI.Sample.Path n m} {S : Progressions m}
    {U : Fin I.n → ℕ} {w : Pt n → ℝ}

variable {f l p : ℕ} {L B : ℝ} {S₀ : DK.Frame k}
    {G : Law d k} {W : Law f k}



open Signal.Selection
variable {K₀ : Vec d →ₗ[ℝ] Vec d} {T : Vec f →ₗ[ℝ] Vec d} {M₀ : DK.Frame f}
  {P : DI.Sample.Path n J.n} {g₀ : Orbit J.n d k} {H₀ : AddSubgroup (Vec k)}


open Cluster
variable (g : Orbit n d k)

def negative (G : Law d k) : Law d k where
  Ω i j l := - G.Ω i j l
  alternating x i := by simp [sum_neg_distrib,G.alternating]

lemma negative.cross (G : Law d k) (x y : Vec d) :
    (negative G).cross x y = -G.cross x y := by
  ext
  simp [negative,Law.cross,sum_neg_distrib]

lemma law_height (hf : Data F b) (h : 3*b ≤ L) : LowLaw F.G L := by
  intro x y s t hs ht hx hy i
  apply (Signal.bound_cross hf hs ht hx hy i).trans
  have hb : 0 ≤ b := by linarith only [hf.large]
  have he : b ≤ exp b := by linarith only [add_one_le_exp b]
  have hc : b^2*exp b ≤ exp L := by
    rw [sq]
    apply (mul_le_mul_of_nonneg_right (mul_self_le_mul_self hb he) (exp_pos b).le).trans
    rw [← exp_add,← exp_add,exp_le_exp]
    linarith only [h]
  rw [mul_right_comm _ t s]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hs) ht

lemma LowLaw.negative (h : LowLaw G L) : LowLaw (DH.negative G) L := by
  intro x y s t hs ht hx hy i
  simpa only [negative.cross,Pi.neg_apply,abs_neg] using h x y s t hs ht hx hy i

def reflection (G : Law d k) (g : Orbit n d k) : Cluster n d k d where
  S := full k
  M := DK.Frame.start d
  T := LinearMap.id
  K := 0
  W := negative G
  X := direction g
  Z x := 0 - (principal g x).2
  pure := pure_zero.sub (Pure.of_principal g)

lemma rows_identity (x : Vec k) : rowsMap (full k) x = x :=
  funext fun i => full_row i x

lemma diagonal {x : Twin d d}
    (h : inPlane (DK.Frame.start d) LinearMap.id 0 x) : x.1 = x.2 := by
  obtain ⟨_,a,e⟩ := h
  simpa only [LinearMap.id_apply,LinearMap.zero_apply,add_zero] using e

end DH
end FourTerm
