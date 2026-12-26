module

public import FourTermBound.DVXSizeLemmas

@[expose] public section

/-!
# The factor of the active rows, with the sizes chosen

Written by Claude (step C4 for `SampleContacts`; DS section 2: "Declare every
parameter axis with log T_i < R^500 short ... DD applies in consecutive
indices"). `ActiveFactors` leaves the mesh `M`, the plan, the budget `b₂`, the
level `L`, the length `N` and the split into kept and frozen variables open,
under thirteen size conditions. Here they are chosen at a model budget `bm`:
`M = ⌈exp(bm^10000)^3⌉`, `b₂ = bm^35`, `N = ⌈exp(bm^7000000)⌉`,
a level `L` of at least `2 bm^52500`, and the kept variables are any set `keep` of variables whose sides are at least
`exp τ` with `2 bm^7000000 ≤ τ`. Every size condition is proved. The result:
outside a set of samples of probability at most `2 exp(-bm^2/2)`, every row
of an expansion that is active at a level `δ ≥ 2 exp(-bm^2/2)` on a slice has
its factor on the box of the kept variables at the level `L`.
-/

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DX
open DN DN.LiftLaw DP DT Cubes Cubes.Count DH

lemma hundred_of_big {x : ℝ} (h : (10:ℝ)^600 ≤ x) : 100 ≤ x := by
  have h2 : (10:ℝ)^2 ≤ 10^600 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have h3 : (100:ℝ) = 10^2 := by norm_num
  rw [h3]
  exact h2.trans h

lemma exp_half (y : ℝ) : exp (-y) = exp (-(y/2)) * exp (-(y/2)) := by
  rw [← exp_add]
  congr 1
  ring

/-- Markov's inequality in the form used for the bad samples. -/
lemma markov_half {δ e Pr : ℝ} (he : 0 < e) (hδ : 2*e ≤ δ) (hm : δ/4 * Pr ≤ e*e) :
    Pr ≤ 2*e := by
  by_contra hcon
  have hP : 2*e < Pr := not_le.mp hcon
  have ha : e/2 ≤ δ/4 := by linarith only [hδ]
  have hb : 0 < e/2 := by linarith only [he]
  have h1 : e/2 * (2*e) < δ/4 * Pr :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_left hP hb)
      (mul_le_mul_of_nonneg_right ha (by linarith only [hP,he]))
  have e2 : e/2 * (2*e) = e*e := by ring
  rw [e2] at h1
  exact absurd (lt_of_lt_of_le h1 hm) (lt_irrefl _)

lemma half_room {e l₁ l₂ c : ℝ} (h1 : l₁ + l₂ ≤ c/2) (h2 : e ≤ c/2) : e ≤ c - l₁ - l₂ := by
  linarith only [h1,h2]

lemma log_ceil_exp (y : ℝ) : y ≤ Real.log ((⌈exp y⌉₊ : ℕ) : ℝ) := by
  have h := Nat.le_ceil (exp y)
  calc y = Real.log (exp y) := (Real.log_exp y).symm
    _ ≤ Real.log ((⌈exp y⌉₊ : ℕ) : ℝ) := Real.log_le_log (exp_pos y) h

lemma data_room {x : ℝ} (hx : 100 ≤ x) : 4*(x^49)^185 ≤ (x^35)^289 := by
  have e1 : (x^49)^185 = x^9065 := by rw [← pow_mul]
  have e2 : (x^35)^289 = x^10115 := by rw [← pow_mul]
  rw [e1,e2]
  have a1 := pstep hx (show 9065 < 10115 by norm_num)
  have a0 : 0 ≤ x^9065 := pow_nonneg (by linarith only [hx]) _
  linarith only [a1,a0]

lemma ceil_cube {W : ℝ} (hW : 1 ≤ W) :
    W^3 ≤ ((⌈W^3⌉₊ : ℕ) : ℝ) ∧ ((⌈W^3⌉₊ : ℕ) : ℝ) ≤ 2 * W^3 := by
  have h3 : 1 ≤ W^3 := one_le_pow₀ hW
  have hc := Nat.ceil_lt_add_one (show 0 ≤ W^3 by linarith only [h3])
  exact ⟨Nat.le_ceil _,by linarith only [hc,h3]⟩

lemma width_large {x : ℝ} (hx : 100 ≤ x) : 100 ≤ exp (x^10000) := by
  have a0 := pstep hx (show 0 < 10000 by norm_num)
  rw [pow_zero] at a0
  have a1 := add_one_le_exp (x^10000)
  linarith only [a0,a1]

/-- A slice at a log scale is a slice at any larger log scale. -/
lemma slice_raise {J : Box} {V : Progressions J.n} {b c : ℝ} (h : DI.Slice b J V)
    (hbc : b ≤ c) : DI.Slice c J V :=
  ⟨h.subset,h.step.trans (exp_le_exp.mpr hbc),fun i =>
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg hbc)) (Nat.cast_nonneg _)).trans
      (h.length i)⟩

/-- On an axis whose side is at least `exp τ`, the pieces of a plan with mesh
at most `2 exp(x^10000)^3` have length at least `exp(x^7000000)`. -/
lemma plan_long {n₁ : ℕ} {V : Progressions n₁} {q₁ M₁ : ℕ} (Q : Parts.Plan V q₁ M₁)
    (j : Fin n₁) {x τ side : ℝ} (hx : 100 ≤ x) (hτ : 2 * x^7000000 ≤ τ)
    (hM0 : (0:ℝ) < M₁) (hM : (M₁:ℝ) ≤ 2 * exp (x^10000)^3)
    (hside : exp τ ≤ side) (hlen : side * exp (-x) ≤ V.len j) :
    ⌈exp (x^7000000)⌉₊ ≤ 2 * (Q.group j).len := by
  have hblock : ((V.len j : ℕ) : ℝ) ≤ (M₁:ℝ)^4 * ((Q.group j).len : ℝ) := by
    exact_mod_cast (Q.group j).length
  have hA : exp τ * exp (-x) ≤ (M₁:ℝ)^4 * ((Q.group j).len : ℝ) :=
    ((mul_le_mul_of_nonneg_right hside (exp_pos _).le).trans hlen).trans hblock
  have hlong := kept_long hx le_rfl hτ hM0 hM hA
  have hN : ⌈exp (x^7000000)⌉₊ ≤ (Q.group j).len := Nat.ceil_le.mpr hlong
  omega

variable {p d C : ℕ} {w t : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

section chart
variable {A : Chart p w U}

/-- The long variables of a chart at the threshold `τ`: those whose side is
at least `exp τ`. -/
def longAxis (A : Chart p w U) (τ : ℝ) : Fin A.total → Prop :=
  fun j => exp τ ≤ (A.sides j : ℝ)

/-- At the sample `R`: every row of an expansion of a test that is active at
the level `δ` on a slice has its factor, at the level `L`, on the
box of the long variables, for every value of the other variables. -/
def WindowRows (A : Chart p w U) (bm δ L : ℝ) (keep : Fin A.total → Prop) (a : Pt I.n → ℝ) {n : ℕ}
    (H : Fin n → DG.Term I.n) (R : Drawn A) : Prop :=
  ∀ V : Progressions A.total, DI.Slice bm A.box V →
  ∀ (d' k' : ℕ) (F : Test d' k') (β : ℝ) (D : DJ.Expansion F β)
    (g : Orbit A.total d' k') (u : Pt k'),
    Data F bm → 0 ≤ β → β ≤ bm^6 →
    u ∈ Signal.active D V.support (a ∘ R.R.site) g.X g.Z δ →
    ∃ i, ∃ v : Pt 1, smallRow v (exp (10*(bm^35)^290)) ∧
      ∀ w₀ : Pt (frozenCount keep),
        Nonempty ((ScalarPartner.character (H i).F.G v (H i).g).Factor u F.G
          (Groups.head (restrict V (frontEquiv keep))).box L
          (keepPath ((siteOf R.R).perm (frontEquiv keep))
            (Groups.head (restrict V (frontEquiv keep))) w₀)
          (keepOrbit (permOrbit g (frontEquiv keep))
            (Groups.head (restrict V (frontEquiv keep))) w₀))

/-- DS section 2 with the sizes chosen: a short list of partner terms and a
set of bad samples of probability at most `2 exp(-bm^2/2)`, outside which
`WindowRows` holds. -/
def WindowFactors (Q₀ : Rule (Drawn A)) (bm δ L : ℝ) (keep : Fin A.total → Prop) (a : Pt I.n → ℝ) : Prop :=
  ∃ (n : ℕ) (H : Fin n → DG.Term I.n) (bad : Drawn A → Prop),
    (n:ℝ) ≤ exp (bm^10000) ∧
    (∀ i, Data (H i).F (4*(bm^49)^185)) ∧
    Q₀.prob bad ≤ 2 * exp (-(bm^2/2)) ∧
    ∀ R ∈ Q₀.nodes, ¬ bad R → WindowRows A bm δ L keep a H R

theorem window_factor_chart {Q₀ : Rule (Drawn A)} {bm τ δ L : ℝ} {keep : Fin A.total → Prop} {a : Pt I.n → ℝ}
    (hbm : (10:ℝ)^600 ≤ bm) (hn : (A.total:ℝ) ≤ bm)
    (hτ : 2 * bm^7000000 ≤ τ) (hδ : 2 * exp (-(bm^2/2)) ≤ δ)
    (hL : 2 * bm^52500 ≤ L)
    (hkeep : ∀ j, keep j → exp τ ≤ (A.sides j : ℝ))
    (h : ActiveFactors Q₀ bm a) : WindowFactors Q₀ bm δ L keep a := by
  obtain ⟨n,H,q,u₀,hcount,hdat,hu0,hu,hs⟩ := h
  have hx : (100:ℝ) ≤ bm := hundred_of_big hbm
  have hx1 : (1:ℝ) ≤ bm := by linarith only [hx]
  have he : 0 < exp (-(bm^2/2)) := exp_pos _
  have hδ0 : 0 < δ := by linarith only [hδ,he]
  refine ⟨n,H,fun R => δ/4 < u₀ R,hcount,fun i => (hdat i).1,?_,?_⟩
  · have hm := rule_markov Q₀ hu0 (δ/4)
    have hsq := exp_half (bm^2)
    exact markov_half he hδ (hm.trans (hu.trans_eq hsq))
  · intro R hR hgood V hV d' k' F β D g u hF hβ0 hβ hact
    have hle : u₀ R ≤ δ/4 := not_lt.mp hgood
    have hsmall : 2 * u₀ R < δ := by linarith only [hle,hδ0]
    obtain ⟨i,hi⟩ := hs R hR V hV d' k' F β δ D g u hF hβ0 hβ hact hsmall
    have hWl := width_large hx
    have hW1 : (1:ℝ) ≤ exp (bm^10000) := by linarith only [hWl]
    have hW0 : 0 < exp (bm^10000) := exp_pos _
    obtain ⟨hMl,hMu⟩ := ceil_cube hW1
    have hcube : exp (bm^10000) ≤ exp (bm^10000)^3 := le_self_pow₀ hW1 (by norm_num)
    have hM100 : 100 ≤ ⌈exp (bm^10000)^3⌉₊ := by
      exact_mod_cast (show (100:ℝ) ≤ ((⌈exp (bm^10000)^3⌉₊ : ℕ) : ℝ) by
        linarith only [hWl,hcube,hMl])
    have hqpos := (hdat i).2.1
    have hqW := (hdat i).2.2
    have hqM : q i ≤ ⌈exp (bm^10000)^3⌉₊ := by
      exact_mod_cast (show (q i:ℝ) ≤ ((⌈exp (bm^10000)^3⌉₊ : ℕ) : ℝ) by
        linarith only [hqW,hcube,hMl])
    have hM0 : (0:ℝ) < ((⌈exp (bm^10000)^3⌉₊ : ℕ) : ℝ) := by
      linarith only [hMl,hcube,hW0]
    have hnn : (0:ℝ) ≤ (A.total:ℝ) := Nat.cast_nonneg _
    have hc := mesh_half hW1 hnn hδ0.le hMl (mesh_room hx hδ hn)
    have hc0 : 0 < δ / 2 / exp (bm^10000) := div_pos (half_pos hδ0) hW0
    have htail := tail_small hx hδ
    have hrow : Pairs.rowLevel (bm^35) = (bm^35)^1500 := rfl
    have hb35 : bm ≤ bm^35 := le_self_pow₀ hx1 (by norm_num)
    have hkc : (keptCount keep : ℝ) ≤ bm :=
      (Nat.cast_le.mpr (keptCount_le keep)).trans hn
    refine ⟨i,hi ⌈exp (bm^10000)^3⌉₊ (Parts.plan V hqpos hM100 hqM) (bm^35) L
      ⌈exp (bm^7000000)⌉₊ (keptCount keep) (frozenCount keep)
      (frontEquiv keep) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · exact lt_of_le_of_lt hc (half_lt_self hc0)
    · exact hx.trans hb35
    · exact hkc.trans (hb35.trans (le_self_pow₀ (hx1.trans hb35) (by norm_num)))
    · intro j
      exact plan_long (Parts.plan V hqpos hM100 hqM) _ hx hτ hM0 hMu
        (show exp τ ≤ ((A.sides (frontEquiv keep
          (Fin.castAdd (frozenCount keep) j)) : ℕ) : ℝ) from
          hkeep _ (frontEquiv_front keep j))
        (hV.length _)
    · have e : (bm^35)^200000 = bm^7000000 := by rw [← pow_mul]
      rw [e]
      exact log_ceil_exp _
    · exact hF.increase hb35
    · have e : (bm^35)^2 = bm^70 := by rw [← pow_mul]
      rw [e]
      exact hβ.trans (pow_le_pow_right₀ hx1 (by norm_num))
    · exact data_room hx
    · exact half_room hc htail
    · rw [hrow]
      have e : (bm^35)^1500 = bm^52500 := by rw [← pow_mul]
      rw [e]
      have a0 : 0 ≤ bm^52500 := pow_nonneg (by linarith only [hx]) _
      linarith only [a0,hL]
    · rw [hrow]
      exact (level_q hx (Nat.cast_nonneg _) hqW).trans (exp_le_exp.mpr hL)
    · rw [hrow]
      exact (level_m hx hkc hM0.le hMu).trans (exp_le_exp.mpr hL)
    · rw [hrow]
      exact (level_sq hx (Nat.cast_nonneg _) hkc hM0.le hMu).trans (exp_le_exp.mpr hL)

end chart

section atlas
variable {δ₀ : ℝ} (S : Atlas p w U) (call : Call p C δ₀ w t I f U) (y : Center U)

/-- DS section 2 with the sizes chosen, for the actual sampling rule and a
real function bounded by one on the sites. -/
theorem window_factor {bm τ δ L : ℝ}
    {keep : Fin ((S.actualDensities call).atlas y).total → Prop} (hb : budget p w ≤ bm) (hE : bm^10000 ≤ E p)
    (hbm : (10:ℝ)^600 ≤ bm) (hτ : 2 * bm^7000000 ≤ τ)
    (hδ : 2 * exp (-(bm^2/2)) ≤ δ) (hL : 2 * bm^52500 ≤ L)
    (hkeep : ∀ j, keep j → exp τ ≤ (((S.actualDensities call).atlas y).sides j : ℝ))
    (a : Pt I.n → ℝ) (ha : ∀ x ∈ I.sites, |a x| ≤ 1) :
    WindowFactors (A := (S.actualDensities call).atlas y) (S.draw call y) bm δ L keep a :=
  window_factor_chart hbm
    ((((S.actualDensities call).atlas y).parameters.dim call).trans
      ((budget_ge p w).trans hb))
    hτ hδ hL hkeep (active_factor S call y hb hE hbm a ha)

end atlas

end DX
end FourTerm
