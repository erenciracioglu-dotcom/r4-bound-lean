module

public import FourTermBound.DVPeriodicModes

@[expose] public section

/-!
# Shifts of the coefficients are not seen by a spatial linear character

Written by Claude (step C4 for `SampleContacts`; the replacement for DH (5)
in section 2 of the DS note: "These assertions hold also with any one spatial
linear character outside the density", DN section 3). Astra's
`DM.Range.periodic` says that a translation of the coefficient space does
not change the mean of a profile against a weight that is periodic with an
integer period. Its proof uses the weight only through `SplitWeight`: along
two shifts of the panel the weight is a product of a function of the first
step and a function of the second. A weight that is multiplied by a factor
of modulus at most one under every shift of the panel (for instance a linear
character with real frequencies) has this property for all shifts, so the
same proof applies with period one.
-/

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
variable [DecidableEq κ] {R : κ → κ → Pt d} {F : Panel I.n κ → ℂ}

/-- A weight on panels that is multiplied by a factor of modulus at most one
under every shift. -/
def TwistedPanel {n : ℕ} (F : Panel n κ → ℂ) : Prop :=
  ∃ χ : Panel n κ → ℂ, (∀ V, ‖χ V‖ ≤ 1) ∧ ∀ X V, F (X + V) = F X * χ V

omit [Fintype κ] [DecidableEq κ] in
lemma TwistedPanel.split {n : ℕ} {F : Panel n κ → ℂ} (h : TwistedPanel F)
    (hf : ∀ X, ‖F X‖ ≤ 1) (a c : κ → ℤ) : SplitWeight a c F := by
  obtain ⟨χ,hχ,hF⟩ := h
  intro i j X
  refine ⟨fun y => F X * χ (stepRow i a y),fun z => χ (stepRow j c z),fun y => ?_,
    fun z => hχ _,fun y z => ?_⟩
  · rw [norm_mul]
    exact (mul_le_mul (hf X) (hχ _) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
  · show F (X + stepRow i a y + stepRow j c z) =
      F X * χ (stepRow i a y) * χ (stepRow j c z)
    rw [hF,hF]

/-- `periodic_mode` for a twisted weight: both shifts are taken in the
integral panel lattice itself. -/
theorem twisted_mode (hb : 100 ≤ b) (hn : (I.n:ℝ) ≤ b) (hs : Rows I S b)
    (hD : 0 < D) (hd : (D:ℝ) ≤ exp b) (hk : b^4 ≤ k) (hi : I.Long k)
    (h : Ranked U (exp k)) (hR : ∀ s t, smallRow (R s t) (exp b))
    (hf : ∀ X, ‖F X‖ ≤ 1) (hp : TwistedPanel F)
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
  have h1 : ((1:ℕ):ℝ) ≤ exp b := by
    rw [Nat.cast_one]
    exact one_le_exp (by linarith only [hb])
  obtain ⟨s,t,hz⟩ := repeats_detect (q := 1) one_pos (Z:=Z) he
  have ha := repeated h1 (unit_bound s)
  have hc := repeated h1 (unit_bound t)
  exact two_shifts hb hn hs hD hd hk hi h (contract_size hb hk hs hR ha hc) hz
    ha hc hf (hp.split hf _ _) ((pair_delta o U R D _ _).offset Y)

namespace Range
variable (h : Range U S b k)

/-- `Range.periodic` for a twisted weight. -/
theorem twisted (hD : 0 < D) (hd : (D:ℝ) ≤ exp b) (hh : Profile f D b)
    (hf : ∀ X, ‖F X‖ ≤ 1) (hp : TwistedPanel F)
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
  exact twisted_mode (h.base.trans he) (h.dim.trans he) (h.rows.relax he)
    hD (hd.trans hu) hk h.long h.ranked ha hf hp Z o Y

end Range
end DM
end FourTerm
