module

public import FourTermBound.DVDFPinPair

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

open Peel
variable {t : Finset β} {w : β → α} {y : β → δ} {j : ℕ} {l v : ℝ}

structure Budget (B c l : ℝ) : Prop where
  gain : 96*(B^2)⁻¹ ≤ c
  upper : c ≤ 1
  price : exp (-B) ≤ l
  cap : l ≤ 2

lemma Budget.positive (h : Budget B c l) : 0 < l := (exp_pos _).trans_le h.price

lemma Budget.sign (h : Budget B c l) : 0 ≤ c :=
  (show 0 ≤ 96*(B^2)⁻¹ by positivity).trans h.gain

lemma Budget.range (h : Budget B c l) : 0 ≤ (1+c)*l ∧ (1+c)*l ≤ 4 :=
  ⟨mul_nonneg (by linarith only [h.sign]) h.positive.le,by
    linarith only [mul_le_mul_of_nonneg_right h.upper h.positive.le,h.cap]⟩

def compare (P : Link Ω Ξ β α δ) (a d : Ω → ℝ) (b : Ξ → ℝ) (c l : ℝ) :=
  P.pairing a b - (1+c)*l*P.pairing d b

theorem Frame.selected (h : Frame P B (j+1)) (hc : Budget B c l)
    (ha : Bench P.μ P.m P.X a d P.s B c l v) (hb : Piece P.ν P.n P.Y P.s B b t y)
    (hw : ∀ i ∈ t, w i ∈ (P.μ i).atoms) :
    (P.cut t w y).compare a d b c l ≤ 5*l*amount P.ν P.n P.Y b t y*exp (-(20*B)) := by
  obtain ⟨hA,hD⟩ := ha.diffuse h.site hc.price hb.sub hb.cost hw
  have hf := (h.fix (hb.narrow h.site.large) hw hb.valid).fits
  exact hf.retained hc.gain hc.upper hc.positive ha.value.1 (exp_pos _)
    ((exp_pos _).trans hb.large) rfl
    (ha.bound h.site hc.sign hc.upper hc.positive.le hb.sub hb.cost hw) hA hD
    (hb.diffuse h.path)

theorem Frame.stopped (h : Frame P B j) (hc : Budget B c l)
    (ha : Bench P.μ P.m P.X a d P.s B c l v) (hb : admissible P.n b)
    (hm : mass P.n b ≤ exp (-(20*B))) :
    P.compare a d b c l ≤ 25*exp (-(10*B)) :=
  h.fits.residual ha.first ha.second hb
    (h.site.mass_cap P.z fun x hx => (ha.first x hx).2)
    (h.site.mass_cap P.z fun x hx => (ha.second x hx).2) hm hc.range.1 hc.range.2


end Link
end DF.Tensor
end FourTerm
