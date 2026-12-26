module

public import FourTermBound.DVDU
public import FourTermBound.DVBlocks

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
attribute [local irreducible] B E K P

variable {p C d a n d₀ k₀ u : ℕ} {x w t δ : ℝ} {I : Box} {f : Pt I.n → ℝ} {U : Fiber I d}
    {F : Test d₀ k₀}

lemma Call.u_bound (h : Call p C δ w t I f U) (hu : u ≤ d*(2*pairs p+1)) :
    (u:ℝ) ≤ B p := by
  have h₀ := h.forecast.base 0 u (Nat.zero_le _) hu
  have h₁ : 0 ≤ log (1/t) := log_nonneg ((le_div_iff₀ h.target).mpr (by simpa using h.below))
  have h₂ : 0 < gap p := (exp_pos _).trans_le h.forecast.gapLo
  have h₃ : 0 ≤ log (1/gap p) := log_nonneg
    ((le_div_iff₀ h₂).mpr (by linarith only [h.forecast.gapHi]))
  have h₄ : u ≤ vars p I.n 0 u := Nat.le_add_left _ _
  linarith only [h₀,h₁,h₃,Nat.cast_nonneg (α:=ℝ) I.n,Nat.cast_nonneg (α:=ℝ) d,
    (Nat.cast_le.mpr h₄ : (u:ℝ) ≤ vars p I.n 0 u)]

theorem Data.increase (h : Data F x) {y : ℝ} (hy : x ≤ y) : Data F y := by
  refine ⟨h.large.trans hy,h.horiz.trans hy,h.central.trans hy,
    fun i j l => (h.coeff i j l).trans (exp_monotone hy),?_⟩
  intro b b' z z' r hr hb hb' hz hz' h₁ h₂
  exact (h.lip b b' z z' r hr hb hb' hz hz' h₁ h₂).trans
    (mul_le_mul_of_nonneg_right (exp_monotone hy) hr)

lemma from_test (hx : 100 ≤ x) (h : Data F x) (g : Orbit n d₀ k₀) (u : Pt n) :
    Smoothing.TestBounds (g.translate F u) (Smoothing.earlyLip x) := by
  have hh := h.test_bounds g u
  exact ⟨hh.cap,hh.periodic,hh.lip.increase
    (exp_monotone (le_self_pow₀ (by linarith only [hx]) (by decide : (100004:ℕ) ≠ 0)))⟩

namespace DJ
open Smoothing

lemma Length.increase {b b' N : ℝ} {i : ℕ} (h : Length b N i)
    (hn : 0 ≤ N) (h' : b ≤ b') : Length b' N i :=
  ⟨(mul_le_mul_of_nonneg_left (exp_monotone (neg_le_neg h')) hn).trans h.1,
    h.2.trans (mul_le_mul_of_nonneg_left (exp_monotone h') hn)⟩

/-- Real sizes and progression lengths after the residue restriction of DT. -/
structure Big (x : ℝ) {l : ℕ} (R : Blocks n a l) (V : Progressions n) (N : Vec a) : Prop where
  pos : ∀ i, 0 < N i
  big : ∀ i, exp (x^100000) < N i ^ 2
  step : (V.step:ℝ) ≤ exp (x^253)
  lin : ∀ i, Length (x^253) (N i ^ 2) (V.len (R.r i))
  paired : ∀ i j, Length (x^253) (N i) (V.len (R.x i j)) ∧
    Length (x^253) (N i) (V.len (R.y i j))
  range : ∀ z ∈ V.support, ∀ i, |(R.products z i:ℝ)| ≤ exp (x^253)*N i^2

lemma big_threshold {N : ℝ} (hx : 100 ≤ x) (hn : 0 < N)
    (h : exp (x^100000) < N^2) : exp (djBudget x ^ 200) ≤ N := by
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) hn.le
  apply le_trans _ h.le
  rw [sq,← exp_add,djBudget,← pow_mul,show (300:ℕ)*200=60000 from rfl]
  apply exp_monotone
  have he := power_step hx (by decide : 60000 < 100000)
  have hu : 1 ≤ x := by linarith only [hx]
  have hv : 1 ≤ x^60000 := one_le_pow₀ hu
  linarith only [he,hv]

theorem inputs (h : Call p C δ w t I f U) (hg : GroupSize C t d₀ k₀)
    (hu : u ≤ d*(2*pairs p+1)) (ha : a ≤ d) (hn : n ≤ u)
    {R : Blocks n a (pairs p)} {V : Progressions n} {N : Vec a}
    (hb : Big (B p) R V N) (hF : Data F (B p)) :
    Input C (djBudget (B p)) R V F N := by
  have hx := h.forecast.large
  have h₁ : 1 ≤ B p := by linarith only [hx]
  have h₂ : B p ≤ djBudget (B p) := le_self_pow₀ h₁ (by decide : (300:ℕ) ≠ 0)
  have h₃ : B p^253 ≤ djBudget (B p) := pow_le_pow_right₀ h₁ (by decide : 253 ≤ 300)
  have hn' := (Nat.cast_le.mpr hn).trans (h.u_bound hu)
  have hl := (h.forecast.labels 0 u d₀ k₀ (Nat.zero_le _) hu hg).2.2
  refine ⟨h.forecast.threshold.trans h₂,?_,?_,hF.increase h₂,
    fun i => big_threshold hx (hb.pos i) (hb.big i),hb.step.trans (exp_monotone h₃),
    fun i => (hb.lin i).increase (sq_nonneg _) h₃,
    fun i j => ⟨(hb.paired i j).1.increase (hb.pos i).le h₃,
    (hb.paired i j).2.increase (hb.pos i).le h₃⟩,?_⟩
  · simp only [Nat.cast_add,Nat.cast_ofNat,djBudget]
    have he := power_step hx (by decide : 1 < 300)
    rw [pow_one] at he
    linarith only [hn',hF.horiz,hF.central,hx,he]
  · exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C ha)).trans hl
  · intro z hz i
    apply (hb.range z hz i).trans
    apply mul_le_mul_of_nonneg_right (exp_monotone _) (sq_nonneg _)
    linarith only [h₃,h₂,h₁]

end DJ
end FourTerm
