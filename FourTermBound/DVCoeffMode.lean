module

public import FourTermBound.DVNonSite

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DM
variable {κ : Type} [Fintype κ] [DecidableEq κ] {I : Box} {b : ℝ}
  {S : Fin I.n → κ → Finset ℤ}
variable {k : ℝ} {d D : ℕ} {U : Fiber I d} {r : Pt d} {a c : κ → ℤ}
variable {F : Panel I.n κ → ℂ}

open DK Grid
variable {o : κ} {R : κ → κ → Pt d}
variable {w : κ → ℤ} {Z : κ → κ → Vec d}

omit [DecidableEq κ] in
lemma character_add (R : κ → κ → Pt d) (D : ℕ) (X Y : κ → κ → Vec d) :
    character R D (X+Y) = character R D X * character R D Y := by
  simp only [character,pair,rowValue,Pi.add_apply,mul_add,sum_add_distrib,add_div,wave.add]

/-- Translation on the real kernel of an evaluation, before the
Fourier sum. The statement includes the empty observation w=0. -/
theorem translate_character (hb : 100 ≤ b) (hn : (I.n:ℝ) ≤ b) (hs : Rows I S b)
    (hD : 0 < D) (hd : (D:ℝ) ≤ exp b) (hk : b^4 ≤ k) (hi : I.Long k)
    (h : Ranked U (exp k)) (hR : ∀ s t, smallRow (R s t) (exp b))
    (hw : w o = 1 ∨ w = 0) (hu : ∀ t, |(w t:ℝ)| ≤ exp b/2)
    (hW : ∀ s t, U.W.mem (Z s t)) (hz : ∀ s t, Z s t = Z t s)
    (hr : readAt Z w = 0) (g : Pt I.n → ℂ) (hg : ∀ x, ‖g x‖ ≤ 1)
    (L : Panel I.n κ →+ ℝ) (l : ℝ) (Y : Panel I.n κ) :
    ‖cavg (avg.rectangle S) (fun X => wave (L X+l) * g (mulPt (X+Y) w) *
      character R D (polar o U (X+Y)+Z)) -
      cavg (avg.rectangle S) (fun X => wave (L X+l) * g (mulPt (X+Y) w) *
      character R D (polar o U (X+Y)))‖ ≤ 2 * exp (-b) := by
  simp only [character_add,← mul_assoc,cavg.mul_right]
  rw [← mul_sub_one,norm_mul,mul_comm]
  by_cases he : pair R Z = 0
  · simp only [character,he,zero_div,wave.zero,sub_self,norm_zero,zero_mul]
    positivity
  have ht := norm_sub_le (character R D Z) 1
  simp only [character,wave.norm,norm_one] at ht
  exact mul_le_mul (by simpa only [character,one_add_one_eq_two] using ht)
    (non_site hb hn hs hD hd hk hi h hR hw hu hW hz hr he g hg L l Y) (norm_nonneg _) (by norm_num)

end DM

end FourTerm
