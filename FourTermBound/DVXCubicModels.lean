module

public import FourTermBound.DVXCubicWide
public import FourTermBound.DVXAffineModels

@[expose] public section

/-!
# The models of DP at order three for the actual sampling rule

Written by Claude (step C2 for `SampleContacts`). The assembly follows the
order-two files `DVXAffineAtom`, `DVXAffineReturn` and `DVXAffineModels`. The
atoms are a site twist times a test with one central coordinate along an orbit
(`TwistTest`); the local tests on a slice are tests along an orbit with data
bound `b` (`LocalTest`) and, more generally, the functions of the class `BillTest`.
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
variable {A : Chart p w U} {r s l l' : ℝ}

lemma TwistTest.bound {u : Pt I.n → ℂ} (h : TwistTest A r l u) :
    ∀ x ∈ I.sites, ‖u x‖ ≤ 1 := by
  obtain ⟨τ,m,F,g,hτ,-,he⟩ := h
  intro x hx
  rw [he x,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have hc : |g.test F x| ≤ 1 :=
    show |F.F (g.X x) (g.Z x)| ≤ 1 from
      abs_le.mpr ⟨by linarith only [(F.cap (g.X x) (g.Z x)).1],(F.cap (g.X x) (g.Z x)).2⟩
  exact (mul_le_mul (hτ.1 x hx) hc (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)

lemma TwistTest.enlarge {u : Pt I.n → ℂ} (h : TwistTest A r l u) (hrs : r ≤ s)
    (hl : l ≤ l') : TwistTest A s l' u := by
  obtain ⟨τ,m,F,g,hτ,hF,he⟩ := h
  exact ⟨τ,m,F,g,hτ.enlarge hrs,data_mono hF hl,he⟩

lemma TwistTest.conjugate {u : Pt I.n → ℂ} (h : TwistTest A r l u) :
    TwistTest A r l (fun x => conj (u x)) := by
  obtain ⟨τ,m,F,g,hτ,hF,he⟩ := h
  refine ⟨fun x => conj (τ x),m,F,g,hτ.conjugate,hF,fun x => ?_⟩
  show conj (u x) = conj (τ x) * ((g.test F x : ℝ) : ℂ)
  rw [he x,map_mul,Complex.conj_ofReal]

lemma LocalTest.cap {m : ℕ} {χ : Pt m → ℂ} (h : LocalTest m l χ) (z : Pt m) :
    ‖χ z‖ ≤ 1 := by
  obtain ⟨d',k',F,g,-,he⟩ := h
  rw [he z,Complex.norm_real,Real.norm_eq_abs]
  show |F.F (g.X z) (g.Z z)| ≤ 1
  exact abs_le.mpr ⟨by linarith only [(F.cap (g.X z) (g.Z z)).1],(F.cap (g.X z) (g.Z z)).2⟩

lemma box_dim_le (A : Chart p w U) : I.n ≤ A.total := by
  unfold Chart.total Chart.longs
  omega

lemma cubic_test_budget (hb : 100 ≤ b) : b ≤ 4*(b^49)^185 := by
  have hb1 : (1:ℝ) ≤ b := by linarith only [hb]
  have h1 : b ≤ (b^49)^185 :=
    (le_self_pow₀ hb1 (by norm_num : 49*185 ≠ 0)).trans_eq (pow_mul b 49 185)
  linarith only [h1,hb]

/-- Real DP models at `j = 3`. Their atoms are real parts of rotated site
twists times tests with one central coordinate along an orbit. -/
abbrev Cubic (A : Chart p w U) (b : ℝ) (a₀ : Pt I.n → ℝ) :=
  Model I.sites (level b) (rate b) (oriented (TwistTest A ((b^32)^60) (4*(b^49)^185)))
    (Quiet I.sites (TwistTest A ((b^32)^60) (4*(b^49)^185)) (rate b)) a₀

variable {a₀ : Pt I.n → ℝ}

theorem cubic_exists (A : Chart p w U) (b : ℝ) (ha : ∀ x ∈ I.sites, |a₀ x| ≤ 1) :
    Nonempty (Cubic A b a₀) :=
  local_model ⟨_,I.origin⟩ (level_pos b) (rate_pos b) (fun _ ht => ht.bound) ha

/-- The residual of a model at order three against a twist times a test with
one central coordinate and data bound `b`, on the box. -/
theorem cubic_ambient (D : Cubic A b a₀) (hb : 100 ≤ b) {τ : Pt I.n → ℂ} {m : ℕ}
    {F : Test m 1} (o : Orbit I.n m 1) (ht : Twist A b τ) (hF : Data F b) :
    correlation I.sites (fun x => τ x * ((o.test F x : ℝ) : ℂ))
      (fun x => a₀ x - sumAt (rate b) D.g x) ≤ exp (-(b^4)) := by
  have hu : TwistTest A ((b^32)^60) (4*(b^49)^185)
      (fun x => τ x * ((o.test F x : ℝ) : ℂ)) :=
    ⟨τ,m,F,o,ht.enlarge (smaller_budget hb),data_mono hF (cubic_test_budget hb),fun _ => rfl⟩
  exact (D.residual hu hu.bound).trans (scalar_error hb)

/-- A DP expansion at order three: a finite combination of site twists times
tests along orbits, with the number of terms and the total weight counted. -/
def CubicMixture (A : Chart p w U) (r l s : ℝ) (g : Pt I.n → ℂ) : Prop :=
  ∃ (m : ℕ) (c : Fin m → ℂ) (u : Fin m → Pt I.n → ℂ),
    (m:ℝ)+(∑ i, ‖c i‖) ≤ s ∧ (∀ i, TwistTest A r l (u i)) ∧ ∀ x, g x = ∑ i, c i * u i x

lemma CubicMixture.pack {ι : Type} [Fintype ι] {g : Pt I.n → ℂ} (c : ι → ℂ)
    (u : ι → Pt I.n → ℂ) (hc : (Fintype.card ι:ℝ)+(∑ i, ‖c i‖) ≤ s)
    (ht : ∀ i, TwistTest A r l (u i)) (he : ∀ x, g x = ∑ i, c i * u i x) :
    CubicMixture A r l s g := by
  let e := (Fintype.equivFin ι).symm
  refine ⟨_,c ∘ e,u ∘ e,?_,fun i => ht (e i),?_⟩
  · simp only [Function.comp_apply,e.sum_comp (fun i => ‖c i‖)]
    exact hc
  intro x
  exact (he x).trans (e.sum_comp (fun i => c i * u i x)).symm

lemma CubicMixture.pair {g₁ g₂ : Pt I.n → ℂ} {l₁ l₂ : ℝ}
    (h₁ : CubicMixture A r l l₁ g₁) (h₂ : CubicMixture A r l l₂ g₂)
    (z : ℂ) (hz : ‖z‖ = 1) (hs : l₁+l₂ ≤ s) :
    CubicMixture A r l s (fun x => g₁ x + z*g₂ x) := by
  obtain ⟨m,c,u,hc,hu,he⟩ := h₁
  obtain ⟨n,e,v,hd,hv,hf⟩ := h₂
  apply CubicMixture.pack (Sum.elim c (fun i => z*e i)) (Sum.elim u v)
  · simp only [Fintype.card_sum,Fintype.card_fin,Nat.cast_add,Fintype.sum_sum_type,
      Sum.elim_inl,Sum.elim_inr,norm_mul,hz,one_mul]
    linarith only [hc,hd,hs]
  · rintro (i|i)
    · exact hu i
    · exact hv i
  intro x
  simp only [he x,hf x,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,mul_sum,mul_assoc]

section real
variable (D : Cubic A b a₀)

def cubicModel (D : Cubic A b a₀) (x : Pt I.n) : ℂ := ↑(sumAt (rate b) D.g x)

theorem cubic_expansion (hb : 100 ≤ b) :
    CubicMixture A (b^10000) (4*(b^49)^185) (exp (b^9001)) (cubicModel D) := by
  choose u z hu hz he using fun i => (D.atoms i).expand
  apply CubicMixture.pack
    (Sum.elim (fun i => (rate b:ℂ)*(z i/2)) (fun i => (rate b:ℂ)*(conj (z i)/2)))
    (Sum.elim u (fun i x => conj (u i x)))
  · have hc (i) : ‖conj (z i)‖ = 1 := by rw [RCLike.norm_conj,hz]
    simp only [Fintype.card_sum,Fintype.card_fin,Nat.cast_add,Fintype.sum_sum_type,
      Sum.elim_inl,Sum.elim_inr,atom_price (hz _),atom_price (hc _),
      sum_const,card_univ,nsmul_eq_mul]
    linarith only [D.complex_price hb]
  · rintro (i|i)
    · exact (hu i).enlarge (fits_budget hb) le_rfl
    · exact (hu i).conjugate.enlarge (fits_budget hb) le_rfl
  intro x
  simp only [cubicModel,sumAt,Complex.ofReal_sum,Complex.ofReal_mul,he,
    Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,mul_add,sum_add_distrib,mul_assoc]

end real

section complex
variable {g : Pt I.n → ℂ}
variable (X : Cubic A b (fun x => (g x).re)) (Y : Cubic A b (fun x => (g x).im))

def cubicPair (X : Cubic A b (fun x => (g x).re)) (Y : Cubic A b (fun x => (g x).im))
    (x : Pt I.n) := cubicModel X x + Complex.I*cubicModel Y x

lemma cubic_decomposition (x : Pt I.n) :
    g x - cubicPair X Y x =
      (↑((g x).re-sumAt (rate b) X.g x):ℂ) +
      Complex.I*(↑((g x).im-sumAt (rate b) Y.g x):ℂ) := by
  rw [cubicPair,cubicModel,cubicModel,Complex.ofReal_sub,Complex.ofReal_sub]
  linear_combination -(Complex.re_add_im (g x))

lemma cubic_mixture (hb : 100 ≤ b) :
    CubicMixture A (b^10000) (4*(b^49)^185) (exp (b^10000)) (cubicPair X Y) :=
  (cubic_expansion X hb).pair (cubic_expansion Y hb) _ Complex.norm_I (pair_price hb)

lemma cubic_complex_ambient (hb : 100 ≤ b) {τ : Pt I.n → ℂ} {m : ℕ} {F : Test m 1}
    (o : Orbit I.n m 1) (ht : Twist A b τ) (hF : Data F b) :
    ‖cavg I.sites (fun x => τ x * ((o.test F x : ℝ) : ℂ) * (g x - cubicPair X Y x))‖ ≤
      exp (-(b^2)) := by
  have he (x : Pt I.n) : τ x * ((o.test F x : ℝ) : ℂ) * (g x - cubicPair X Y x) =
      τ x * ((o.test F x : ℝ) : ℂ) * ↑((g x).re-sumAt (rate b) X.g x) +
      Complex.I*(τ x * ((o.test F x : ℝ) : ℂ) * ↑((g x).im-sumAt (rate b) Y.g x)) := by
    rw [cubic_decomposition,mul_add,mul_left_comm (τ x * ((o.test F x : ℝ) : ℂ)) Complex.I]
  rw [cavg.congr (fun x _ => he x),cavg.add,cavg.mul]
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_I,one_mul]
  exact (add_le_add (cubic_ambient X hb o ht hF) (cubic_ambient Y hb o ht hF)).trans
    (sum_errors hb (by decide) (by decide))

lemma cubic_complex_slice (Q : Drawn A) (V : Progressions A.total) (χ : Pt A.total → ℂ) :
    ‖cavg V.support (fun z => (g (Q.R.site z)-cubicPair X Y (Q.R.site z)) * χ z)‖ ≤
      ‖cavg V.support (fun z =>
        (((g (Q.R.site z)).re - sumAt (rate b) X.g (Q.R.site z) : ℝ) : ℂ) * χ z)‖ +
      ‖cavg V.support (fun z =>
        (((g (Q.R.site z)).im - sumAt (rate b) Y.g (Q.R.site z) : ℝ) : ℂ) * χ z)‖ := by
  have he (z : Pt A.total) : (g (Q.R.site z)-cubicPair X Y (Q.R.site z)) * χ z =
      (((g (Q.R.site z)).re - sumAt (rate b) X.g (Q.R.site z) : ℝ) : ℂ) * χ z +
      Complex.I * ((((g (Q.R.site z)).im - sumAt (rate b) Y.g (Q.R.site z) : ℝ) : ℂ) * χ z) := by
    rw [cubic_decomposition,add_mul,mul_assoc]
  rw [cavg.congr (fun z _ => he z),cavg.add,cavg.mul]
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_I,one_mul]

end complex

section lift
variable (H : LiftLaw A) (call : Call p C δ w t I f U)
variable (D : Cubic A b a₀)

/-- DP (2) at `j = 3` for a real model: one function with small mean
dominates, on every slice and against every local test, the slice mean of the
function minus its model. -/
theorem cubic_return (hb : B p ≤ b) (hE : b^10000 ≤ E p)
    (hs : H.Single call b) (hc : H.Comparison call (b^32))
    (hf : ∀ x ∈ I.sites, |a₀ x| ≤ 1) :
    ∃ u, (H.law call).apply u ≤ exp (-(b^3)) ∧
      ∀ Q ∈ (H.law call).nodes, ∀ V, DI.Slice b A.box V → ∀ χ, BillTest A.total b χ →
        ‖cavg V.support (fun z =>
          ((a₀ (Q.R.site z) - sumAt (rate b) D.g (Q.R.site z) : ℝ) : ℂ) * χ z)‖ ≤ u Q := by
  have hi : (I.n:ℝ) ≤ b :=
    ((Nat.cast_le.mpr (box_dim_le A)).trans (A.parameters.dim call)).trans hb
  obtain ⟨u,hu,hv⟩ := cubic_wide H call hb hc D.trunc call.dim hi D.small
  refine ⟨fun Q => u Q + discardedMean (b:=b) A D.R Q,?_,?_⟩
  · rw [Rule.add]
    exact (add_le_add hu (H.tail_mean call D hb hE hs hf)).trans
      (sum_errors (A.big.trans hb) (by decide) (by decide))
  intro Q hQ V ht χ hχ
  have hh := (hv V ht Q hQ).2 χ hχ
  change ‖cavg V.support (fun z => (D.H (Q.R.site z):ℂ) * χ z)‖ ≤ u Q at hh
  have he (z : Pt A.total) :
      ((a₀ (Q.R.site z) - sumAt (rate b) D.g (Q.R.site z) : ℝ) : ℂ) * χ z =
      (D.H (Q.R.site z) : ℂ) * χ z + (D.R (Q.R.site z) : ℂ) * χ z := by
    have h1 : a₀ (Q.R.site z) - sumAt (rate b) D.g (Q.R.site z) =
        D.H (Q.R.site z) + D.R (Q.R.site z) := by
      linarith only [D.spec (Q.R.site z)]
    rw [h1,Complex.ofReal_add,add_mul]
  have hR : avg V.support (fun z => ‖(D.R (Q.R.site z) : ℂ) * χ z‖) ≤
      avg V.support (fun z => |D.R (Q.R.site z)|) :=
    avg.mono fun z _ => by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (hχ.cap z)
  rw [cavg.congr (fun z _ => he z),cavg.add]
  exact (norm_add_le _ _).trans (add_le_add hh
    ((cavg.norm_le_avg _ _).trans (hR.trans (tail_slice ht D.R Q))))

end lift

section atlas
variable (S : Atlas p w U) (call : Call p C δ w t I f U) (y : Center U)

/-- The same for the actual sampling rule of the atlas. -/
theorem cubic_on_atoms (hb : budget p w ≤ b) (hE : b^10000 ≤ E p)
    {a₀ : Pt I.n → ℝ} (hf : ∀ x ∈ I.sites, |a₀ x| ≤ 1)
    (D : Cubic ((S.actualDensities call).atlas y) b a₀) :
    ∃ u, (S.draw call y).apply u ≤ exp (-(b^3)) ∧
      ∀ Q ∈ (S.draw call y).nodes, ∀ V,
        DI.Slice b ((S.actualDensities call).atlas y).box V →
        ∀ χ, BillTest ((S.actualDensities call).atlas y).total b χ →
        ‖cavg V.support (fun z =>
          ((a₀ (Q.R.site z) - sumAt (rate b) D.g (Q.R.site z) : ℝ) : ℂ) * χ z)‖ ≤ u Q := by
  have hh := (budget_ge p w).trans hb
  have hx : 1 ≤ b := by linarith only [S.reference.big,hh]
  have hs := S.actual_single call y hb
    ((pow_le_pow_right₀ hx (by decide : 100 ≤ 10000)).trans hE)
  have hu : (b^32)^100 ≤ E p := by
    rw [← pow_mul]
    exact (pow_le_pow_right₀ hx (by decide)).trans hE
  have hc := S.actual_comparison call y
    (hb.trans (le_self_pow₀ hx (by decide : (32:ℕ) ≠ 0))) hu
  exact cubic_return (S.precise call y) call D hh hE hs hc hf

end atlas

/-- DP (1)-(2) at `j = 3`: for every bounded function on the box a model that
is a counted combination of twists times tests, the ambient estimate against
twists times tests with one central coordinate, and one function with small
mean that bounds, for every slice and every local test, the slice mean of the
function minus its model. -/
def CubicModels (Q : Rule (Drawn A)) (b : ℝ) : Prop :=
  ∀ g : Pt I.n → ℂ, (∀ x ∈ I.sites, ‖g x‖ ≤ 1) →
    ∃ (m : Pt I.n → ℂ) (u : Drawn A → ℝ),
      CubicMixture A (b^10000) (4*(b^49)^185) (exp (b^10000)) m ∧
      (∀ (τ : Pt I.n → ℂ) (k : ℕ) (F : Test k 1) (o : Orbit I.n k 1), Twist A b τ →
        Data F b →
        ‖cavg I.sites (fun x => τ x * ((o.test F x : ℝ) : ℂ) * (g x-m x))‖ ≤
          exp (-(b^2))) ∧
      Q.apply u ≤ exp (-(b^2)) ∧
      ∀ R ∈ Q.nodes, ∀ V, DI.Slice b A.box V → ∀ χ, BillTest A.total b χ →
        ‖cavg V.support (fun z => (g (R.R.site z)-m (R.R.site z)) * χ z)‖ ≤ u R

section atlas
variable (S : Atlas p w U) (call : Call p C δ w t I f U) (y : Center U)

/-- The models of DP at order three for the actual sampling rule of the atlas. -/
theorem cubic_models (hb : budget p w ≤ b) (hE : b^10000 ≤ E p) :
    CubicModels (S.draw call y) b := by
  intro g hg
  have hr (x) (hx : x ∈ I.sites) : |(g x).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (hg x hx)
  have hi (x) (hx : x ∈ I.sites) : |(g x).im| ≤ 1 :=
    (Complex.abs_im_le_norm _).trans (hg x hx)
  obtain ⟨X⟩ := cubic_exists ((S.actualDensities call).atlas y) b hr
  obtain ⟨Y⟩ := cubic_exists ((S.actualDensities call).atlas y) b hi
  have hl := S.reference.big.trans ((budget_ge p w).trans hb)
  obtain ⟨u,hu,h₁⟩ := cubic_on_atoms S call y hb hE hr X
  obtain ⟨v,hv,h₂⟩ := cubic_on_atoms S call y hb hE hi Y
  refine ⟨cubicPair X Y,fun Q => u Q + v Q,cubic_mixture X Y hl,
    fun _ _ _ o ht hF => cubic_complex_ambient X Y hl o ht hF,?_,?_⟩
  · rw [Rule.add]
    exact (add_le_add hu hv).trans (sum_errors hl (by decide) (by decide))
  intro R hR V hV χ hχ
  exact (cubic_complex_slice X Y R V χ).trans
    (add_le_add (h₁ R hR V hV χ hχ) (h₂ R hR V hV χ hχ))

end atlas

end DX

end FourTerm
