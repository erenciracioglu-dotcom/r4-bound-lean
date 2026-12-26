module

public import FourTermBound.DVXCubicModels
public import FourTermBound.DVXTwistPart
public import FourTermBound.DVDHChoose

@[expose] public section

/-!
# A partner atom on a frozen piece

Written by Claude (step C4 for `SampleContacts`, front end; DS section 2 up to
the freezing). If a bounded function along a sample path has a noticeable mean
against a local function of the class `BillTest` on a slice, then one atom of
its model at order three has a noticeable mean against the same local function,
and after freezing the twist of that atom the untwisted test along the orbit of
the atom keeps a noticeable mean on one piece of a plan.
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

open DN DN.LiftLaw DP DT Cubes Cubes.Count
open scoped ComplexConjugate

variable {p d C : ℕ} {w t δ b : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}
variable {A : Chart p w U}

/-- Markov's inequality for a rule. -/
lemma rule_markov {α : Type} (Q : Rule α) {u : α → ℝ} (hu : ∀ i ∈ Q.nodes, 0 ≤ u i)
    (x : ℝ) : x * Q.prob (fun i => x < u i) ≤ Q.apply u := by
  rw [Rule.prob,← Q.mul]
  refine Q.mono fun i hi => ?_
  show x * (if x < u i then 1 else 0) ≤ u i
  by_cases h : x < u i
  · rw [ite_eq_left h,mul_one]
    exact h.le
  · rw [ite_eq_right h,mul_zero]
    exact hu i hi

/-- The zero function is in the class `BillTest`. -/
lemma BillTest.zero (m : ℕ) (b : ℝ) : BillTest m b (fun _ => 0) := by
  refine ⟨fun _ => by simp,0,Fin.elim0,Fin.elim0,?_,fun j => j.elim0,fun z => ?_⟩
  · simp only [Finset.univ_eq_empty,Finset.sum_empty]
    exact (exp_pos _).le
  · simp only [Finset.univ_eq_empty,Finset.sum_empty,sub_zero,norm_zero]
    exact (exp_pos _).le

lemma cavg_lin {α ι : Type} [Fintype ι] (s : Finset α) (c : ι → ℂ) (F : ι → α → ℂ) :
    cavg s (fun z => ∑ i, c i * F i z) = ∑ i, c i * cavg s (F i) := by
  simp only [cavg]
  rw [Finset.sum_comm,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum,mul_div_assoc]

/-- If a weighted sum with total weight at most `W - n` over `n` terms is at
least `D > 0`, one term is at least `D / W`. -/
lemma mixture_pick {n : ℕ} (c : Fin n → ℂ) (a : Fin n → ℝ) {W D : ℝ} (hW : 0 < W)
    (hD : 0 < D) (hc : (n:ℝ) + ∑ i, ‖c i‖ ≤ W) (hsum : D ≤ ∑ i, ‖c i‖ * a i) :
    ∃ i, D ≤ W * a i := by
  by_contra hcon
  have hlt : ∀ i, a i < D / W := fun i =>
    (lt_div_iff₀' hW).mpr (lt_of_not_ge fun hge => hcon ⟨i,hge⟩)
  have h3 : ∑ i, ‖c i‖ * a i ≤ ∑ i, ‖c i‖ * (D / W) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hlt i).le (norm_nonneg _)
  have h3' : ∑ i, ‖c i‖ * (D / W) = (∑ i, ‖c i‖) * (D / W) := (Finset.sum_mul _ _ _).symm
  have h4 : (∑ i, ‖c i‖) * (D / W) = (∑ i, ‖c i‖) / W * D := by ring
  have h5 : 1 * D ≤ (∑ i, ‖c i‖) / W * D := by linarith only [hsum,h3,h3',h4]
  have h6 : W ≤ ∑ i, ‖c i‖ := (one_le_div hW).mp (le_of_mul_le_mul_right h5 hD)
  have h7 : (n:ℝ) ≤ 0 := by linarith only [hc,h6]
  have h8 : n = 0 := Nat.cast_eq_zero.mp (le_antisymm h7 (Nat.cast_nonneg n))
  subst h8
  rw [Finset.univ_eq_empty,Finset.sum_empty] at h6
  exact absurd h6 (not_le.mpr hW)

/-- From the models at order three: a fixed counted list of atoms and one
function with small mean such that, for every sample, slice and local function
whose mean against the given function exceeds the value of that function at
the sample, one atom of the list has a mean of at least the excess divided by
the weight bound. -/
theorem partner_atom {Q : Rule (Drawn A)} (hQ : CubicModels Q b) (hb : 100 ≤ b)
    (g : Pt I.n → ℂ) (hg : ∀ x ∈ I.sites, ‖g x‖ ≤ 1) :
    ∃ (n : ℕ) (v : Fin n → Pt I.n → ℂ) (u : Drawn A → ℝ),
      (n:ℝ) ≤ exp (b^10000) ∧
      (∀ i, TwistTest A (b^10000) (4*(b^49)^185) (v i)) ∧
      (∀ R ∈ Q.nodes, 0 ≤ u R) ∧ Q.apply u ≤ exp (-(b^2)) ∧
      ∀ R ∈ Q.nodes, ∀ V, DI.Slice b A.box V → ∀ χ, BillTest A.total b χ →
        u R < ‖cavg V.support (fun z => g (R.R.site z) * χ z)‖ →
        ∃ i, ‖cavg V.support (fun z => g (R.R.site z) * χ z)‖ - u R ≤
          exp (b^10000) * ‖cavg V.support (fun z => v i (R.R.site z) * χ z)‖ := by
  obtain ⟨m,u,⟨n,c,v,hc,hv,hm⟩,-,hu,hs⟩ := hQ g hg
  refine ⟨n,v,u,?_,hv,?_,hu,?_⟩
  · have h0 : 0 ≤ ∑ i, ‖c i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
    linarith only [hc,h0]
  · intro R hR
    have h := hs R hR (DH.whole A.box) (DH.whole_slice hb A.box) (fun _ => 0)
      (BillTest.zero _ _)
    exact (norm_nonneg _).trans h
  · intro R hR V hV χ hχ hpos
    have h1 := hs R hR V hV χ hχ
    have e : ∀ z, g (R.R.site z) * χ z =
        (g (R.R.site z) - m (R.R.site z)) * χ z +
          ∑ i, c i * (v i (R.R.site z) * χ z) := by
      intro z
      have e2 : ∑ i, c i * (v i (R.R.site z) * χ z) = m (R.R.site z) * χ z := by
        rw [hm (R.R.site z),Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
      rw [e2]
      ring
    have e3 : cavg V.support (fun z => g (R.R.site z) * χ z) =
        cavg V.support (fun z => (g (R.R.site z) - m (R.R.site z)) * χ z) +
          ∑ i, c i * cavg V.support (fun z => v i (R.R.site z) * χ z) := by
      rw [cavg.congr (fun z _ => e z),cavg.add,cavg_lin]
    have h2 : ‖cavg V.support (fun z => g (R.R.site z) * χ z)‖ ≤
        u R + ∑ i, ‖c i‖ * ‖cavg V.support (fun z => v i (R.R.site z) * χ z)‖ := by
      rw [e3]
      refine (norm_add_le _ _).trans (add_le_add h1 ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_mul]
    exact mixture_pick c _ (exp_pos _) (sub_pos.mpr hpos) hc (by linarith only [h2])

section atlas
variable (S : Atlas p w U) (call : Call p C δ w t I f U) (y : Center U)

/-- DS section 2 up to the freezing, for the actual sampling rule. There are a
counted list of tests with one central coordinate along orbits on the sites,
each with a modulus, and one nonnegative function `u` with small mean, such
that: whenever the mean of the given function along a sample path against a
local function `χ` on a slice exceeds `u` at the sample, one test of the list
has, on one piece of any plan with its modulus whose mesh is fine enough, a
mean against `χ` of at least the excess divided by the weight bound, less the
two losses of the freezing. -/
theorem partner_piece (hb : budget p w ≤ b) (hE : b^10000 ≤ E p)
    (g : Pt I.n → ℂ) (hg : ∀ x ∈ I.sites, ‖g x‖ ≤ 1) :
    ∃ (n : ℕ) (k : Fin n → ℕ) (F : ∀ i, Test (k i) 1) (o : ∀ i, Orbit I.n (k i) 1)
      (q : Fin n → ℕ) (u : Drawn ((S.actualDensities call).atlas y) → ℝ),
      (n:ℝ) ≤ exp (b^10000) ∧
      (∀ i, Data (F i) (4*(b^49)^185) ∧ 0 < q i ∧ (q i:ℝ) ≤ exp (b^10000)) ∧
      (∀ R ∈ (S.draw call y).nodes, 0 ≤ u R) ∧
      (S.draw call y).apply u ≤ exp (-(b^2)) ∧
      ∀ R ∈ (S.draw call y).nodes,
      ∀ V, DI.Slice b ((S.actualDensities call).atlas y).box V →
      ∀ χ, BillTest ((S.actualDensities call).atlas y).total b χ →
        u R < ‖cavg V.support (fun z => g (R.R.site z) * χ z)‖ →
        ∃ i, ∀ (M : ℕ) (Q : Parts.Plan V (q i) M),
          (((S.actualDensities call).atlas y).total:ℝ)/M +
              exp (b^10000) * (16 * ((S.actualDensities call).atlas y).total / M) <
            (‖cavg V.support (fun z => g (R.R.site z) * χ z)‖ - u R) / exp (b^10000) →
          ∃ x ∈ Q.starts,
            (‖cavg V.support (fun z => g (R.R.site z) * χ z)‖ - u R) / exp (b^10000) -
                (((S.actualDensities call).atlas y).total:ℝ)/M -
                exp (b^10000) * (16 * ((S.actualDensities call).atlas y).total / M) ≤
              ‖cavg (Q.piece x).support
                (fun z => (((o i).test (F i) (R.R.site z) : ℝ) : ℂ) * χ z)‖ := by
  have hl : 100 ≤ b := S.reference.big.trans ((budget_ge p w).trans hb)
  obtain ⟨n,v,u,hn,hv,hu0,hu,hs⟩ := partner_atom (cubic_models S call y hb hE) hl g hg
  have hv' : ∀ i, ∃ (τ : Pt I.n → ℂ) (m : ℕ) (F : Test m 1) (o : Orbit I.n m 1),
      Twist ((S.actualDensities call).atlas y) (b^10000) τ ∧ Data F (4*(b^49)^185) ∧
        ∀ x, v i x = τ x * ((o.test F x : ℝ) : ℂ) := hv
  choose τ k F o hτ hF he using hv'
  have hr : (0:ℝ) ≤ b^10000 := pow_nonneg (le_trans (by norm_num) hl) 10000
  have hfreeze := fun i => twist_part_atlas S call y (hτ i) hr
  choose q hq0 hq1 hL using hfreeze
  refine ⟨n,k,F,o,q,u,hn,fun i => ⟨hF i,hq0 i,hq1 i⟩,hu0,hu,?_⟩
  intro R hR V hV χ hχ hpos
  obtain ⟨i,hi⟩ := hs R hR V hV χ hχ hpos
  refine ⟨i,fun M Q hloss => ?_⟩
  have hW : (0:ℝ) < exp (b^10000) := exp_pos _
  have hcav : cavg V.support (fun z => v i (R.R.site z) * χ z) =
      cavg V.support (fun z =>
        τ i (R.R.site z) * ((((o i).test (F i) (R.R.site z) : ℝ) : ℂ) * χ z)) :=
    cavg.congr (fun z _ => by rw [he i (R.R.site z),mul_assoc])
  have ha : (‖cavg V.support (fun z => g (R.R.site z) * χ z)‖ - u R) / exp (b^10000) ≤
      ‖cavg V.support (fun z =>
        τ i (R.R.site z) * ((((o i).test (F i) (R.R.site z) : ℝ) : ℂ) * χ z))‖ := by
    rw [← hcav,div_le_iff₀' hW]
    exact hi
  have hg' : ∀ z ∈ V.support,
      ‖(((o i).test (F i) (R.R.site z) : ℝ) : ℂ) * χ z‖ ≤ 1 := by
    intro z _
    rw [norm_mul]
    have h1 : ‖(((o i).test (F i) (R.R.site z) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real,Real.norm_eq_abs]
      show |(F i).F ((o i).X (R.R.site z)) ((o i).Z (R.R.site z))| ≤ 1
      exact abs_le.mpr ⟨by linarith only [((F i).cap ((o i).X (R.R.site z))
        ((o i).Z (R.R.site z))).1],((F i).cap ((o i).X (R.R.site z))
        ((o i).Z (R.R.site z))).2⟩
    exact (mul_le_mul h1 (hχ.cap z) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
  obtain ⟨x,hx,hfin⟩ := hL i M V Q b hV R hR
    (fun z => (((o i).test (F i) (R.R.site z) : ℝ) : ℂ) * χ z) hg'
    (lt_of_lt_of_le hloss ha)
  exact ⟨x,hx,by linarith only [hfin,ha]⟩

end atlas

end DX

end FourTerm
