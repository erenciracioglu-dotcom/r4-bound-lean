module

public import FourTermBound.DVCoeffTranslate
public import FourTermBound.DVModPeriod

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
variable [DecidableEq κ] {R : κ → κ → Pt d} {q : ℕ} {F : Panel I.n κ → ℂ}

/-- For a test on the spatial residues, both shifts can be
taken in q times the integral panel lattice. -/
theorem periodic_mode (hb : 100 ≤ b) (hn : (I.n:ℝ) ≤ b) (hs : Rows I S b)
    (hD : 0 < D) (hd : (D:ℝ) ≤ exp b) (hk : b^4 ≤ k) (hi : I.Long k)
    (h : Ranked U (exp k)) (hR : ∀ s t, smallRow (R s t) (exp b))
    (hq : 0 < q) (hq' : (q:ℝ) ≤ exp b)
    (hf : ∀ X, ‖F X‖ ≤ 1) (hp : PeriodicPanel q F)
    (Z : Space U.W κ) (o : κ) (Y : Panel I.n κ) :
    ‖cavg (avg.rectangle S) (fun X => F X * character R D (polar o U (X+Y)+Z.val)) -
      cavg (avg.rectangle S) (fun X => F X * character R D (polar o U (X+Y)))‖ ≤
        2 * exp (-b) := by
  simp only [character_add,← mul_assoc,cavg.mul_right]
  rw [← mul_sub_one,norm_mul,mul_comm]
  by_cases he : pair R Z.val = 0
  · simp only [character,he,zero_div,wave.zero,sub_self,norm_zero,zero_mul]
    positivity
  have ht := norm_sub_le (character R D Z.val) 1
  simp only [character,wave.norm,norm_one,one_add_one_eq_two] at ht
  apply mul_le_mul ht _ (norm_nonneg _) (by norm_num)
  obtain ⟨s,t,hz⟩ := repeats_detect hq (Z:=Z) he
  have ha := repeated hq' (unit_bound s)
  have hc := repeated hq' (unit_bound t)
  exact two_shifts hb hn hs hD hd hk hi h (contract_size hb hk hs hR ha hc) hz
    ha hc hf (hp.split hf _ _) ((pair_delta o U R D _ _).offset Y)

namespace Range
variable (h : Range U S b k)

theorem periodic (hD : 0 < D) (hd : (D:ℝ) ≤ exp b) (hh : Profile f D b)
    (hq : 0 < q) (hq' : (q:ℝ) ≤ exp b) (hf : ∀ X, ‖F X‖ ≤ 1) (hp : PeriodicPanel q F)
    (Z : Space U.W κ) (o : κ) (Y : Panel I.n κ) :
    ‖cavg (avg.rectangle S) (fun X => F X * f (h.sample o Y X+Z)) -
      cavg (avg.rectangle S) (fun X => F X * f (h.sample o Y X))‖ ≤ exp (-(b^2)) := by
  apply hh.compare h.base h.copies hD hd h.rows.present (fun X _ => hf X)
  intro u h₁
  have hb : 1 ≤ b := by linarith only [h.base]
  have he := le_self_pow₀ hb (by decide : (9:ℕ) ≠ 0)
  have hu := exp_monotone he
  have hk : (b^9)^4 ≤ k := by rw [← pow_mul]; exact h.cost
  have ha (s t : κ) : smallRow (unpack κ d u s t) (exp (b^9)) :=
    fun j => (pack_small h₁ s t j).trans (exp_monotone (pow_le_pow_right₀ hb (by decide : 5 ≤ 9)))
  simp only [Fourier.character,packed_character]
  exact periodic_mode (h.base.trans he) (h.dim.trans he) (h.rows.relax he)
    hD (hd.trans hu) hk h.long h.ranked ha hq (hq'.trans hu) hf hp Z o Y

theorem periodic_real (hD : 0 < D) (hd : (D:ℝ) ≤ exp b) (hh : Profile f D b)
    (hq : 0 < q) (hq' : (q:ℝ) ≤ exp b) (G : Panel I.n κ → ℝ)
    (hf : ∀ X, |G X| ≤ 1) (hp : ∀ X V : Panel I.n κ, G (X + q • V) = G X)
    (Z : Space U.W κ) (o : κ) (Y : Panel I.n κ) :
    |avg (avg.rectangle S) (fun X => G X * f (h.sample o Y X+Z)) -
      avg (avg.rectangle S) (fun X => G X * f (h.sample o Y X))| ≤ exp (-(b^2)) := by
  have ht := h.periodic hD hd hh hq hq' (F:=fun X => (G X:ℂ))
    (fun X => by simpa only [Complex.norm_real,Real.norm_eq_abs] using hf X)
    (fun X V => congrArg Complex.ofReal (hp X V)) Z o Y
  simpa only [← Complex.ofReal_mul,cavg.cast,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs] using ht

end Range
end DM
end FourTerm
