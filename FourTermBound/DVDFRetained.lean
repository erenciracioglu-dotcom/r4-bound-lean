module

public import FourTermBound.DVDFLinkScale

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DF.Tensor
open Function
variable {α β δ κ Ω Ξ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq δ]
  [Fintype β] {a d : Ω → ℝ} {b : Ξ → ℝ} {B c C D : ℝ} {k : ℕ}

namespace Link
variable {P : Link Ω Ξ β α δ}

variable {u v M t : ℝ}

theorem Fits.rest_cost (h : Fits P B) (hC : 0 < C) (hD : 0 < D)
    (ha : Diffuse P.μ P.m P.X (fun x => a x/C) P.s B)
    (hb : Diffuse P.ν P.n P.Y (fun x => b x/D) P.s B) :
    |P.rest a b| ≤ 4*(B^2)⁻¹ * (C*D) := by
  have hh := h.diffuse ha hb
  rw [divide_rest,abs_div,abs_of_pos (mul_pos hC hD),div_le_iff₀ (mul_pos hC hD)] at hh
  exact hh

lemma signed_arithmetic {A D L W : ℝ} (hc : 96*(B^2)⁻¹ ≤ c) (hc' : c ≤ 1)
    (hu : 0 < u) (hv : 0 ≤ v) (ht : 0 < t) (hm : 0 < M)
    (hs : A - (1+c)*u*D ≤ u*(-c*v+4*t))
    (ha : |L| ≤ 4*(B^2)⁻¹ * (8*u*(v+t)*M))
    (hd : |W| ≤ 4*(B^2)⁻¹ * (8*(v+t)*M)) :
    A*M + L - (1+c)*u*(D*M + W) ≤ 5*u*M*t := by
  have hp : 0 ≤ c := (by positivity : 0 ≤ 96*(B^2)⁻¹).trans hc
  have hh := mul_le_mul_of_nonneg_left (abs_le.mp hd).1
    (show 0 ≤ (1+c)*u by positivity)
  have he : 4*(B^2)⁻¹ * (8*u*(v+t)*M) +
      (1+c)*u*(4*(B^2)⁻¹ * (8*(v+t)*M)) ≤ c*(u*(v+t)*M) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hc (show 0 ≤ u*(v+t)*M by positivity))
    linarith only [mul_le_mul_of_nonneg_right hc'
      (show 0 ≤ u*(4*(B^2)⁻¹ * (8*(v+t)*M)) by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hs hm.le,(abs_le.mp ha).2,hh,he,
    mul_le_mul_of_nonneg_right hc' (show 0 ≤ u*M*t by positivity)]

theorem Fits.retained (h : Fits P B) (hc : 96*(B^2)⁻¹ ≤ c) (hc' : c ≤ 1)
    (hu : 0 < u) (hv : 0 ≤ v) (ht : 0 < t) (hm : 0 < M)
    (he : mass P.n b = M)
    (hs : mass P.m a - (1+c)*u*mass P.m d ≤ u*(-c*v+4*t))
    (ha : Diffuse P.μ P.m P.X (fun x => a x/(8*u*(v+t))) P.s B)
    (hd : Diffuse P.μ P.m P.X (fun x => d x/(8*(v+t))) P.s B)
    (hb : Diffuse P.ν P.n P.Y (fun x => b x/M) P.s B) :
    P.pairing a b - (1+c)*u*P.pairing d b ≤ 5*u*M*t := by
  rw [pairing,pairing,he]
  exact signed_arithmetic hc hc' hu hv ht hm hs
    (h.rest_cost (by positivity) hm ha hb) (h.rest_cost (by positivity) hm hd hb)

end Link
end DF.Tensor
end FourTerm
