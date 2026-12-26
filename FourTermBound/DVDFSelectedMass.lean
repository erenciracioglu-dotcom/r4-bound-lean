module

public import FourTermBound.DVDFEnvelope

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

variable {s u : Finset β} {i : β}

lemma small_count (hb : 100 ≤ B) (hk : k ≤ ⌈100*B⌉₊) : (k:ℝ) ≤ B^13 := by
  have ht := Nat.ceil_lt_add_one (show 0 ≤ 100*B by positivity)
  have hu := pow_le_pow_right₀ (show 1 ≤ B by linarith only [hb]) (by decide : (3:ℕ) ≤ 13)
  nlinarith only [hb,Nat.cast_le (α:=ℝ) |>.mpr hk,ht,hu,
    mul_le_mul_of_nonneg_right hb (sq_nonneg B)]

lemma last_charge (hb : 100 ≤ B) (hl : l ≤ 2) (hm : exp (-(20*B)) < C) :
    5*l*C*exp (-(20*B))+5*exp (-(B^16)/4) ≤ 15*exp (-(20*B))*C := by
  have hp := (exp_pos _).trans hm
  have he : exp (-(B^16)/4) ≤ exp (-(20*B))*C := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hm.le (exp_pos _).le)
    rw [← exp_add,exp_le_exp]
    have hg := pow_le_pow_right₀ (show 1 ≤ B by linarith only [hb]) (by decide : (3:ℕ) ≤ 16)
    nlinarith only [hg,hb,mul_le_mul_of_nonneg_right hb (sq_nonneg B)]
  linarith only [he,mul_le_mul_of_nonneg_right hl (mul_nonneg hp.le (exp_pos (-(20*B))).le)]

omit [DecidableEq β] in
lemma part_price (P : Link Ω Ξ β α δ) (hn : ∀ i, Full (P.ν i))
    (hy : ∀ i ∈ t, y i ∈ (P.ν i).atoms) (a d : Ω → ℝ) (b : Ξ → ℝ) (c l : ℝ) :
    P.compare a d (part P.Y b t y) c l =
      prob P.ν t y * P.compare a d (focus P.ν P.Y t y b) c l := by
  have he (g : Ω → ℝ) :
      P.pairing g (part P.Y b t y) = prob P.ν t y * P.pairing g (focus P.ν P.Y t y b) := by
    have hh := P.pairing_scale g (focus P.ν P.Y t y b) 1 (prob P.ν t y)
    simp only [one_mul] at hh
    rw [funext (part_eq hn hy b P.Y)]
    exact hh
  rw [compare,he,he,compare]
  ring

theorem Frame.piece_bound (h : Frame P B (j+1)) (hp : Coupled P) (hr : B^16 ≤ P.r)
    (hc : Budget B c l) (ha : Bench P.μ P.m P.X a d P.s B c l v)
    (hb : Piece P.ν P.n P.Y P.s B b t y) :
    P.compare a d (part P.Y b t y) c l ≤ 15*exp (-(20*B))*mass P.n (part P.Y b t y) := by
  have hB := h.site.large
  have he := hp.from_sites h.site h.path.full hb.sub (small_count hB hb.cost) hb.valid
    hr ha.first ha.second hb.weight hc (fun w hw =>
      ⟨h.fix (hb.narrow hB) hw hb.valid,h.selected hc ha hb hw⟩)
  rw [part_price _ h.path.full hb.valid,mass_part h.path.full hb.valid,mul_left_comm (15*_)]
  exact mul_le_mul_of_nonneg_left (he.trans (last_charge hB hc.cap hb.large))
    (prob_pos h.path.full hb.valid).le


end Link
end DF.Tensor
end FourTerm
