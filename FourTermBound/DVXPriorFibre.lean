module

public import FourTermBound.DVXNearLaw
public import FourTermBound.DVGapDense
public import FourTermBound.DVRedraw
public import FourTermBound.DVDNDrawSize

@[expose] public section

/-!
# One coefficient of a column combination is close to a fraction

Written by Claude (step C4 for `SampleContacts`; the replacement for DH (5)
in section 2 of the DS note: "The spatial law in column one is a mixture of
intervals ... Fix all entries except one and the translating summand of
that one by averaging. The gap estimate of DD section 1 for a translated
interval target gives DH (5)").

Under the prior of a chart the two seeds are independent and uniform on
rectangles, and an entry of the second seed in a column `some j₀` is uniform
on a symmetric interval of integers. If a real linear combination of the
entries of that column of the sum of the two seeds is within a tolerance of
an integer on a share of the prior, then by redrawing one entry there is a
fibre on which this holds for a share of the values of that entry, and the
gap lemma `DD.dense` applies to its coefficient. With `LiftLaw.near_event`
the same conclusion follows from a share of the actual sampling law.
-/

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DN
variable {p d C : ℕ} {w t c δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

open DT

/-- A centred lattice interval is a band. -/
lemma lattice_band {d₀ h₀ : ℝ} (hd : 0 < d₀) (hh : 0 ≤ h₀) :
    lattice d₀ 0 h₀ = DI.Sample.band ⌊h₀/d₀⌋₊ := by
  ext z
  have hq : 0 ≤ h₀/d₀ := div_nonneg hh hd.le
  have ez : ((z.natAbs : ℕ) : ℝ) = |(z:ℝ)| := by
    rw [Nat.cast_natAbs,Int.cast_abs]
  have eb : (|z| ≤ ((⌊h₀/d₀⌋₊ : ℕ) : ℤ)) ↔ |(z:ℝ)| ≤ ((⌊h₀/d₀⌋₊ : ℕ) : ℝ) := by
    constructor
    · intro h
      exact_mod_cast h
    · intro h
      exact_mod_cast h
  rw [mem_lattice hd,DI.Sample.in_band,eb,sub_zero,abs_mul,abs_of_pos hd]
  constructor
  · intro h
    have h1 : |(z:ℝ)| ≤ h₀/d₀ := by
      rw [le_div_iff₀ hd]
      linarith only [h]
    rw [← ez] at h1 ⊢
    exact_mod_cast Nat.le_floor h1
  · intro h
    have h1 := h.trans (Nat.floor_le hq)
    rw [le_div_iff₀ hd] at h1
    linarith only [h1]

variable {A : Chart p w U}

lemma reset_at (y : Seed A) (l₀ : Fin I.n) (k : Option (Fin A.total)) (z : ℤ) :
    avg.reset y l₀ k z l₀ k = z := by
  simp [avg.reset]

lemma reset_off (y : Seed A) {l l₀ : Fin I.n} (h : l ≠ l₀) (k k' : Option (Fin A.total))
    (z : ℤ) : avg.reset y l₀ k z l k' = y l k' := by
  simp [avg.reset,h]

namespace Chart
variable (A : Chart p w U)

/-- A real linear combination of the entries of the column `some j₀` of the
sum of the two seeds. -/
def colSum (θ : Fin I.n → ℝ) (j₀ : Fin A.total) (X Y : Seed A) : ℝ :=
  ∑ l, θ l * ((X l (some j₀) : ℝ) + (Y l (some j₀) : ℝ))

lemma colSum_add (θ : Fin I.n → ℝ) (j₀ : Fin A.total) (X V Y : Seed A) :
    A.colSum θ j₀ (X + V) Y =
      A.colSum θ j₀ X Y + ∑ l, θ l * (V l (some j₀) : ℝ) := by
  unfold colSum
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro l _
  simp only [Pi.add_apply,Int.cast_add]
  ring

lemma colSum_reset (θ : Fin I.n → ℝ) (j₀ : Fin A.total) (x y : Seed A) (l₀ : Fin I.n)
    (z : ℤ) :
    A.colSum θ j₀ x (avg.reset y l₀ (some j₀) z) =
      (z:ℝ) * θ l₀ + A.colSum θ j₀ x (avg.reset y l₀ (some j₀) 0) := by
  rw [← sub_eq_iff_eq_add]
  unfold colSum
  rw [← sum_sub_distrib,sum_eq_single l₀]
  · rw [reset_at,reset_at,Int.cast_zero]
    ring
  · intro l _ hl
    rw [reset_off y hl,reset_off y hl,sub_self]
  · intro h
    exact absurd (mem_univ l₀) h

/-- Redrawing one entry of the second seed: an event with weight more than
`c₁` under the prior holds, on some fibre, for more than the share `c₁` of
the values of that entry. -/
lemma prior_entry (call : Call p C δ w t I f U) (l₀ : Fin I.n)
    (k₀ : Option (Fin A.total)) (Ev : Inputs A → Prop) {c₁ : ℝ}
    (hc : c₁ < (A.prior call).prob Ev) :
    ∃ (x y : Seed A), A.supports true x ∧ A.supports false y ∧
      ∃ sset : Finset ℤ, sset ⊆ A.choices false l₀ k₀ ∧
        c₁ < (sset.card:ℝ)/((A.choices false l₀ k₀).card:ℝ) ∧
        ∀ z ∈ sset, Ev (x,avg.reset y l₀ k₀ z) := by
  let fE : Inputs A → ℝ := fun u => if Ev u then 1 else 0
  have h0 : (A.prior call).prob Ev = avg (A.seeds true) fun x =>
      avg (A.seeds false) fun y =>
        avg (A.choices false l₀ k₀) fun z => fE (x,avg.reset y l₀ k₀ z) := by
    rw [Rule.prob,A.prior_apply call]
    apply avg.congr
    intro x _
    exact (avg.refresh_entry (A.choices false) (A.seeds_pos call false) l₀ k₀
      (fun y => fE (x,y))).symm
  rw [h0] at hc
  obtain ⟨x,hx,h1⟩ := avg.select hc (A.seeds_pos call true)
  obtain ⟨y,hy,h2⟩ := avg.select h1 (A.seeds_pos call false)
  refine ⟨x,y,(A.mem_seeds true x).mp hx,(A.mem_seeds false y).mp hy,
    (A.choices false l₀ k₀).filter fun z => Ev (x,avg.reset y l₀ k₀ z),
    filter_subset _ _,?_,fun _ h => (mem_filter.mp h).2⟩
  simpa only [avg,fE,← sum_filter,sum_const,nsmul_eq_mul,mul_one] using h2

/-- The values of an entry of the second seed in a column `some j₀` form a
band. -/
lemma choices_band (call : Call p C δ w t I f U) (l₀ : Fin I.n) (j₀ : Fin A.total) :
    A.choices false l₀ (some j₀) =
      DI.Sample.band ⌊A.half false (some j₀) / A.pitch l₀ (some j₀)⌋₊ := by
  rw [← lattice_band (A.pitch_pos l₀ (some j₀))
    ((exp_pos _).le.trans (half_min A call false (some j₀)))]
  simp [Chart.choices,Chart.location]

/-- A column combination that is within `tol` of an integer on more than the
share `c₁` of the prior: on a set of more than the share `c₁` of a band the
multiples of the coefficient `θ l₀`, translated by a constant, are within
`tol` of integers. -/
theorem prior_gap (call : Call p C δ w t I f U) (θ : Fin I.n → ℝ) (j₀ : Fin A.total)
    (l₀ : Fin I.n) {tol c₁ : ℝ}
    (hc : c₁ < (A.prior call).prob
      (fun u => |residual (A.colSum θ j₀ u.1 u.2)| ≤ tol)) :
    ∃ (c₂ : ℝ) (sset : Finset ℤ),
      sset ⊆ DI.Sample.band ⌊A.half false (some j₀) / A.pitch l₀ (some j₀)⌋₊ ∧
      c₁ < (sset.card:ℝ) /
        ((DI.Sample.band ⌊A.half false (some j₀) / A.pitch l₀ (some j₀)⌋₊).card:ℝ) ∧
      DD.Near sset (θ l₀) c₂ tol := by
  obtain ⟨x,y,_,_,sset,hsub,hden,hev⟩ := A.prior_entry call l₀ (some j₀) _ hc
  rw [A.choices_band call l₀ j₀] at hsub hden
  refine ⟨A.colSum θ j₀ x (avg.reset y l₀ (some j₀) 0),sset,hsub,hden,fun z hz => ?_⟩
  refine ⟨nearest (A.colSum θ j₀ x (avg.reset y l₀ (some j₀) z)),?_⟩
  have h : |residual (A.colSum θ j₀ x (avg.reset y l₀ (some j₀) z))| ≤ tol := hev z hz
  show |(z:ℝ) * θ l₀ + A.colSum θ j₀ x (avg.reset y l₀ (some j₀) 0) -
      (nearest (A.colSum θ j₀ x (avg.reset y l₀ (some j₀) z)) : ℝ)| ≤ tol
  rw [← A.colSum_reset θ j₀ x y l₀ z]
  exact h

/-- The gap lemma under the prior: if `q₀` times a column combination is
within `DD.tolerance L N` of an integer on more than the share
`exp (-(3*L))` of the prior, every coefficient is close to a fraction with
a small denominator. -/
theorem prior_dense (call : Call p C δ w t I f U) (θ' : Fin I.n → ℝ) (j₀ : Fin A.total)
    (l₀ : Fin I.n) {q₀ N : ℕ} {L : ℝ} (hL : 10 ≤ L) (hN : 0 < N)
    (hn : 20*L ≤ log N)
    (hu : N ≤ ⌊A.half false (some j₀) / A.pitch l₀ (some j₀)⌋₊)
    (hq : 0 < q₀) (hb : (q₀:ℝ) ≤ exp L)
    (hc : exp (-(3*L)) < (A.prior call).prob
      (fun u => |residual (A.colSum (fun l => (q₀:ℝ) * θ' l) j₀ u.1 u.2)| ≤
        DD.tolerance L N)) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ exp (7*L) ∧ ∃ z : ℤ,
      (⌊A.half false (some j₀) / A.pitch l₀ (some j₀)⌋₊:ℝ) * N * |θ' l₀ - z/q| ≤
        exp (20*L) := by
  obtain ⟨c₂,sset,hsub,hden,hnear⟩ :=
    A.prior_gap call (fun l => (q₀:ℝ) * θ' l) j₀ l₀ hc
  exact DD.dense hL hN hn hu hq hb hsub hden hnear

end Chart

namespace LiftLaw
variable (H : LiftLaw A) (call : Call p C δ w t I f U)

/-- The gap lemma under the actual sampling law. If `q₀` times a column
combination of a sample is within `DD.tolerance L N` of an integer with
weight at least `c₁` under the actual law, and `c₁` exceeds
`exp (-(3*(L+1)))` plus the two errors of `near_event`, then every
coefficient is close to a fraction with a small denominator, at the level
`L+1`. -/
theorem law_dense (θ' : Fin I.n → ℝ) (j₀ : Fin A.total) (l₀ : Fin I.n) {q₀ N : ℕ}
    {L bb c₁ : ℝ} (hL : 10 ≤ L) (hN : 0 < N) (hn : 20*(L+1) ≤ log N)
    (hu : N ≤ ⌊A.half false (some j₀) / A.pitch l₀ (some j₀)⌋₊)
    (hq : 0 < q₀) (hb : (q₀:ℝ) ≤ exp L) (hB : 100 ≤ bb) (hNb : log N ≤ bb)
    (hsize : exp (-(3*(L+1))) + 2*exp (-bb) + exp (14*bb*bb) * exp (-(P p^7)) < c₁)
    (hc : c₁ ≤ (H.law call).prob
      (fun R => |residual (A.colSum (fun l => (q₀:ℝ) * θ' l) j₀ R.R.X R.R.Y)| ≤
        DD.tolerance L N)) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ exp (7*(L+1)) ∧ ∃ z : ℤ,
      (⌊A.half false (some j₀) / A.pitch l₀ (some j₀)⌋₊:ℝ) * N * |θ' l₀ - z/q| ≤
        exp (20*(L+1)) := by
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hNe : (N:ℝ) ≤ exp bb := (Real.log_le_iff_le_exp hNr).mp hNb
  have htol : 0 < DD.tolerance L N := by
    unfold DD.tolerance
    exact div_pos (exp_pos _) hNr
  have hbt : exp (-bb) ≤ DD.tolerance L N := by
    unfold DD.tolerance
    rw [le_div_iff₀ hNr]
    have h1 : exp (-bb) * exp bb = 1 := by rw [← exp_add,neg_add_cancel,exp_zero]
    have h2 : exp (-bb) * N ≤ exp (-bb) * exp bb :=
      mul_le_mul_of_nonneg_left hNe (exp_pos _).le
    have h3 : (1:ℝ) ≤ exp (6*L) := one_le_exp (by linarith only [hL])
    linarith only [h1,h2,h3]
  have h1 : (H.law call).prob
      (fun R => |residual (A.colSum (fun l => (q₀:ℝ) * θ' l) j₀ R.R.X R.R.Y)| ≤
        DD.tolerance L N) ≤
      (A.prior call).prob
        (fun u => |residual (A.colSum (fun l => (q₀:ℝ) * θ' l) j₀ u.1 u.2)| ≤
          2 * DD.tolerance L N) + 2*exp (-bb) + exp (14*bb*bb) * exp (-(P p^7)) :=
    H.near_event call (fun u => A.colSum (fun l => (q₀:ℝ) * θ' l) j₀ u.1 u.2)
      (fun V => ∑ l, ((q₀:ℝ) * θ' l) * (V l (some j₀) : ℝ))
      (fun X V Y => A.colSum_add _ j₀ X V Y) htol hB hbt le_rfl
  have hm : (A.prior call).prob
      (fun u => |residual (A.colSum (fun l => (q₀:ℝ) * θ' l) j₀ u.1 u.2)| ≤
        2 * DD.tolerance L N) ≤
      (A.prior call).prob
        (fun u => |residual (A.colSum (fun l => (q₀:ℝ) * θ' l) j₀ u.1 u.2)| ≤
          DD.tolerance (L+1) N) := by
    apply Rule.prob_mono
    intro u _ hu
    refine hu.trans ?_
    unfold DD.tolerance
    have h6 : (2:ℝ) ≤ exp 6 := by
      have h7 := add_one_le_exp (6:ℝ)
      linarith only [h7]
    have e1 : 2 * (exp (6*L) / (N:ℝ)) = exp (6*L) * 2 / N := by ring
    have e2 : exp (6*(L+1)) = exp (6*L) * exp 6 := by
      rw [← exp_add]
      congr 1
      ring
    rw [e1,e2]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h6 (exp_pos _).le) hNr.le
  have h2 : exp (-(3*(L+1))) < (A.prior call).prob
      (fun u => |residual (A.colSum (fun l => (q₀:ℝ) * θ' l) j₀ u.1 u.2)| ≤
        DD.tolerance (L+1) N) := by
    have h3 := hc.trans h1
    linarith only [h3,hm,hsize]
  exact A.prior_dense call θ' j₀ l₀ (by linarith only [hL]) hN hn hu hq
    (hb.trans (exp_le_exp.mpr (le_add_of_nonneg_right zero_le_one))) h2

end LiftLaw
end DN
end FourTerm
