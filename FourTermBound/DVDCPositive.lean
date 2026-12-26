module

public import FourTermBound.DVDCPairTests

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DC
variable {G : Type} [AddCommGroup G] [Fintype G] {q : ℕ} {c ε : ℝ}
  {a b f g : G → ℝ} {d : Bool} {T : G × G ≃+ G × G}

variable {h : G} {R η v p : ℝ}

variable {H L : ℝ} {X Y W : G → ℝ}

open Grid
variable {m : ℕ} {K : ℝ} {T' : G → ℝ}

variable {U : G → ℝ}

/-- The linear cut estimate of CZ (4) for a constant reference.
The error budget p is chosen at a large multiple of v^4 log (2v). -/
def Smooth (G : Type) [AddCommGroup G] [Fintype G] (H ε v p : ℝ) :=
  ∀ f : G → ℝ, Capped f (exp v) → Compared p ((1+ε)^3) (4*exp (-p)) f →
    CutAt (1+H⁻¹) v f

lemma depth_cap (hh : 2 ≤ H) (hl : 2 ≤ L) : 2*L ≤ depth H L := by
  have ho : 1 ≤ (order H L:ℝ) := by exact_mod_cast order_pos hh hl
  linarith only [room hh hl,hh,mul_le_mul_of_nonneg_right ho (show 0 ≤ 2*L by positivity)]

lemma price_square (hh : 2 ≤ H) (hl : 2 ≤ L) (hA : 4 ≤ R) :
    (depth H L)^2 ≤ R * depth H L ^ 4 * log (2*depth H L) := by
  have hv := (broad hh hl).1
  have hu := log_le_sub_one_of_pos (show 0 < (2*depth H L)⁻¹ by positivity)
  rw [log_inv] at hu
  have hi : (2*depth H L)⁻¹ ≤ 1/2 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hv])
  rw [mul_right_comm]
  have ht : 1 ≤ R * log (2*depth H L) := by
    apply le_trans _ (mul_le_mul hA (show 1/2 ≤ log (2*depth H L) by linarith only [hi,hu])
      (by norm_num) (by linarith only [hA]))
    norm_num
  exact (pow_le_pow_right₀ (by linarith only [hv]) (show 2 ≤ 4 by norm_num)).trans
    (le_mul_of_one_le_left (by positivity) ht)

theorem Smooth.stable (hh : 2 ≤ H) (hl : 2 ≤ L) (he : 0 ≤ ε) (he' : ε ≤ 1/4)
    (hp : (depth H L)^2 ≤ p) (hs : Smooth G H ε (depth H L) p)
    (hf : Capped f (exp L)) (hc : Compared p (1+ε) (exp (-p)) f)
    (hb : Most (exp (-p)) (Coupled p ε f)) : Stable H L f := by
  have hh' : Most (exp (-(depth H L)^2)) (Coupled p ε f) :=
    le_trans hb (exp_monotone (neg_le_neg hp))
  apply hh'.weaken
  intro h hu
  have ht := hf.pair h
  exact (hs _ ⟨ht.1,fun x => (ht.2 x).trans (exp_monotone (depth_cap hh hl))⟩
    (hu.compare hc he he')).good (by linarith only [(broad hh hl).1])

end DC
end FourTerm
