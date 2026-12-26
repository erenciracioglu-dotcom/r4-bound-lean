module

public import FourTermBound.DVCoeffRegular

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DM
open Grid
variable {κ : Type} {d : ℕ} {I : Box} {U : Fiber I d} {W : Kernel d}

variable [Fintype κ] {D : ℕ} {b k : ℝ} {S : Fin I.n → κ → Finset ℤ}
  {o : κ} {w : κ → ℤ} {Z : Space U.W κ} {f : Space U.W κ → ℝ}

lemma Rows.relax (h : Rows I S b) (h' : b ≤ k) : Rows I S k :=
  ⟨h.dim.trans (exp_monotone h'),h.intervals,
    fun i j => (mul_le_mul_of_nonneg_left (exp_monotone (neg_le_neg h')) (Nat.cast_nonneg _)).trans
      (h.widths i j)⟩

structure Range (U : Fiber I d) (S : Fin I.n → κ → Finset ℤ) (b k : ℝ) : Prop where
  base : 100 ≤ b
  dim : (I.n:ℝ) ≤ b
  copies : (size κ d:ℝ) ≤ b
  rows : Rows I S b
  cost : b^36 ≤ k
  long : I.Long k
  ranked : Ranked U (exp k)

namespace Range
variable [DecidableEq κ] (h : Range U S b k)

def sample (h : Range U S b k) (o : κ) (Y X : Panel I.n κ) : Space U.W κ :=
  lifted h.ranked o (X+Y)

theorem test_modes (hD : 0 < D) (hd : (D:ℝ) ≤ exp b)
    (hw : w o = 1 ∨ w = 0) (hu : ∀ t, |(w t:ℝ)| ≤ exp b/2)
    (hr : readAt Z.val w = 0) (g : Pt I.n → ℂ) (hg : ∀ x, ‖g x‖ ≤ 1)
    (L : Panel I.n κ →+ ℝ) (l : ℝ) (Y : Panel I.n κ) :
    matched (avg.rectangle S) (fun X => wave (L X+l) * g (mulPt (X+Y) w))
      (fun X => pack D (h.sample o Y X+Z)) (fun X => pack D (h.sample o Y X)) b := by
  intro u h₁
  have hb : 1 ≤ b := by linarith only [h.base]
  have he := le_self_pow₀ hb (by decide : (9:ℕ) ≠ 0)
  have hf := exp_monotone he
  have hk : (b^9)^4 ≤ k := by rw [← pow_mul]; exact h.cost
  have ha (s t : κ) : smallRow (unpack κ d u s t) (exp (b^9)) :=
    fun j => (pack_small h₁ s t j).trans (exp_monotone (pow_le_pow_right₀ hb (by decide : 5 ≤ 9)))
  simp only [Fourier.character,packed_character]
  exact translate_character (h.base.trans he) (h.dim.trans he) (h.rows.relax he)
    hD (hd.trans hf) hk h.long h.ranked ha hw
    (fun t => (hu t).trans (div_le_div_of_nonneg_right hf (by norm_num)))
    (inside Z) (symmetric Z) hr g hg L l Y

/-- Uniform comparison under an arbitrary real coefficient shift
which preserves the evaluation, on any one prescribed cover. -/
theorem translate (hD : 0 < D) (hd : (D:ℝ) ≤ exp b) (hf : Profile f D b)
    (hw : w o = 1 ∨ w = 0) (hu : ∀ t, |(w t:ℝ)| ≤ exp b/2)
    (hr : readAt Z.val w = 0) (g : Pt I.n → ℂ) (hg : ∀ x, ‖g x‖ ≤ 1)
    (L : Panel I.n κ →+ ℝ) (l : ℝ) (Y : Panel I.n κ) :
    ‖cavg (avg.rectangle S) (fun X => wave (L X+l) * g (mulPt (X+Y) w) *
        f (h.sample o Y X+Z)) -
      cavg (avg.rectangle S) (fun X => wave (L X+l) * g (mulPt (X+Y) w) *
        f (h.sample o Y X))‖ ≤ exp (-(b^2)) := by
  apply hf.compare h.base h.copies hD hd h.rows.present _ (h.test_modes hD hd hw hu hr g hg L l Y)
  intro X _
  simp only [norm_mul,wave.norm,one_mul]
  exact hg _

theorem translate_real (hD : 0 < D) (hd : (D:ℝ) ≤ exp b) (hf : Profile f D b)
    (hw : w o = 1 ∨ w = 0) (hu : ∀ t, |(w t:ℝ)| ≤ exp b/2)
    (hr : readAt Z.val w = 0) (g : Pt I.n → ℝ) (hg : ∀ x, |g x| ≤ 1)
    (Y : Panel I.n κ) :
    |avg (avg.rectangle S) (fun X => g (mulPt (X+Y) w) * f (h.sample o Y X+Z)) -
      avg (avg.rectangle S) (fun X => g (mulPt (X+Y) w) * f (h.sample o Y X))| ≤
        exp (-(b^2)) := by
  have ht := h.translate hD hd hf hw hu hr (fun x => (g x:ℂ))
    (fun x => by simpa only [Complex.norm_real,Real.norm_eq_abs] using hg x) 0 0 Y
  simp only [AddMonoidHom.zero_apply,add_zero,wave.zero,one_mul,← Complex.ofReal_mul,cavg.cast,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at ht
  exact ht

end Range
end DM
end FourTerm
