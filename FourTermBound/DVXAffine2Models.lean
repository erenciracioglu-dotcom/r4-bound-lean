module

public import FourTermBound.DVXAffine2Return
public import FourTermBound.DVXPieceModel

@[expose] public section

/-!
# The partner frequencies with free sizes

Written by Claude (step C1 and step C6 for `SampleContacts`, second form).
`affine_partner_model2` is `affine_partner_model` with the sizes apart: the
slice scale is `s`, the net of slices has scale `s₁` with `s ≤ s₁ / 100`,
the comparison scale is `κ`, the twists of the
atoms have budget `κ^60`, the rate of the models is `ρ`, the list has at
most `l` terms where `l` is at least `2 * (2/ρ^2 + 1/ρ)`, the moduli are at
most `exp (κ^60)`, the constant of the piece statement is any `Cw` above `l`
and `exp (κ^60)`, and the mean of the error function is `2 * (e₁ + e₂)` with
the two bills of `affine_return2` as hypotheses. In `affine_partner_model`
all of these are `exp (b^10000)` or `exp (-(b^2))` for the slice scale `b`.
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

variable {p d C : ℕ} {w t δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}
variable {A : Chart p w U}

section real
variable {a₀ : Pt I.n → ℝ} {r L ρ l : ℝ} (D : Affine2 A r L ρ a₀)

/-- The model of a real function, as a complex function. -/
def affineModel2 (D : Affine2 A r L ρ a₀) (x : Pt I.n) : ℂ := ↑(sumAt ρ D.g x)

lemma atom_price2 {z : ℂ} (hρ : 0 < ρ) (hz : ‖z‖ = 1) : ‖(ρ:ℂ)*(z/2)‖ = ρ/2 := by
  rw [norm_mul,norm_div,hz,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hρ,
    show ‖(2:ℂ)‖ = (2:ℝ) by simp]
  ring

/-- A model with rate `ρ` is a mixture with at most `2/ρ^2 + 1/ρ` terms and
weight together. -/
theorem affine_expansion2 (hρ : 0 < ρ) (hl : 2*(1/ρ^2) + 1/ρ ≤ l) :
    AffineMixture A r l (affineModel2 D) := by
  choose u z hu hz he using fun i => (D.atoms i).expand
  apply AffineMixture.pack
    (Sum.elim (fun i => (ρ:ℂ)*(z i/2)) (fun i => (ρ:ℂ)*(conj (z i)/2)))
    (Sum.elim u (fun i x => conj (u i x)))
  · have hc (i) : ‖conj (z i)‖ = 1 := by rw [RCLike.norm_conj,hz]
    have hn := D.count
    have hp := Model.price (D:=D) hρ
    simp only [Fintype.card_sum,Fintype.card_fin,Nat.cast_add,Fintype.sum_sum_type,
      Sum.elim_inl,Sum.elim_inr,atom_price2 hρ (hz _),atom_price2 hρ (hc _),
      sum_const,card_univ,nsmul_eq_mul]
    linarith only [hn,hp,hl]
  · rintro (i|i)
    · exact hu i
    · exact (hu i).conjugate
  intro x
  simp only [affineModel2,sumAt,Complex.ofReal_sum,Complex.ofReal_mul,he,
    Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,mul_add,sum_add_distrib,mul_assoc]

end real

section complex
variable {g : Pt I.n → ℂ} {r L ρ l : ℝ}
variable (X : Affine2 A r L ρ (fun x => (g x).re)) (Y : Affine2 A r L ρ (fun x => (g x).im))

/-- The model of a complex function from the models of its two parts. -/
def affinePair2 (X : Affine2 A r L ρ (fun x => (g x).re))
    (Y : Affine2 A r L ρ (fun x => (g x).im)) (x : Pt I.n) : ℂ :=
  affineModel2 X x + Complex.I*affineModel2 Y x

lemma affine_decomposition2 (x : Pt I.n) :
    g x - affinePair2 X Y x =
      (↑((g x).re-sumAt ρ X.g x):ℂ) +
      Complex.I*(↑((g x).im-sumAt ρ Y.g x):ℂ) := by
  rw [affinePair2,affineModel2,affineModel2,Complex.ofReal_sub,Complex.ofReal_sub]
  linear_combination -(Complex.re_add_im (g x))

lemma affine_mixture2 (hρ : 0 < ρ) (hl : 2*(2*(1/ρ^2) + 1/ρ) ≤ l) :
    AffineMixture A r l (affinePair2 X Y) :=
  (affine_expansion2 X hρ le_rfl).pair (affine_expansion2 Y hρ le_rfl) _ Complex.norm_I
    (by linarith only [hl])

lemma affine_complex_slice2 (Q : Drawn A) (V : Progressions A.total) (χ : Pt A.total → ℂ) :
    ‖cavg V.support (fun z => (g (Q.R.site z)-affinePair2 X Y (Q.R.site z)) * χ z)‖ ≤
      ‖cavg V.support (fun z =>
        (((g (Q.R.site z)).re - sumAt ρ X.g (Q.R.site z) : ℝ) : ℂ) * χ z)‖ +
      ‖cavg V.support (fun z =>
        (((g (Q.R.site z)).im - sumAt ρ Y.g (Q.R.site z) : ℝ) : ℂ) * χ z)‖ := by
  have he (z : Pt A.total) : (g (Q.R.site z)-affinePair2 X Y (Q.R.site z)) * χ z =
      (((g (Q.R.site z)).re - sumAt ρ X.g (Q.R.site z) : ℝ) : ℂ) * χ z +
      Complex.I * ((((g (Q.R.site z)).im - sumAt ρ Y.g (Q.R.site z) : ℝ) : ℂ) * χ z) := by
    rw [affine_decomposition2,add_mul,mul_assoc]
  rw [cavg.congr (fun z _ => he z),cavg.add,cavg.mul]
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_I,one_mul]

end complex

/-- DP (1)-(2) at `j = 2` with free sizes: a mixture with twists at budget
`r` and at most `l` terms and weight, and one function of mean at most `e`
that bounds, on every slice at scale `s` and against every exponential
phase, the slice mean of the function minus the mixture. -/
def AffineModels2 (Q : Rule (Drawn A)) (s r l e : ℝ) : Prop :=
  ∀ g : Pt I.n → ℂ, (∀ x ∈ I.sites, ‖g x‖ ≤ 1) →
    ∃ (m : Pt I.n → ℂ) (u : Drawn A → ℝ),
      AffineMixture A r l m ∧ Q.apply u ≤ e ∧
      ∀ R ∈ Q.nodes, ∀ V, DI.Slice s A.box V → ∀ χ, Phase A.total χ →
        ‖cavg V.support (fun z => (g (R.R.site z)-m (R.R.site z)) * χ z)‖ ≤ u R

/-- From the models: a fixed counted list of atoms and one function with
small mean such that, for every sample, slice and exponential phase whose
mean against the given function exceeds the value of that function at the
sample, one atom of the list has a mean of at least the excess divided by
the weight bound. -/
theorem affine_partner_atom2 {Q : Rule (Drawn A)} {s r l e : ℝ}
    (hQ : AffineModels2 Q s r l e) (hs : 100 ≤ s) (hl : 0 < l)
    (g : Pt I.n → ℂ) (hg : ∀ x ∈ I.sites, ‖g x‖ ≤ 1) :
    ∃ (n : ℕ) (v : Fin n → Pt I.n → ℂ) (u : Drawn A → ℝ),
      (n:ℝ) ≤ l ∧
      (∀ i, TwistPhase A r (v i)) ∧
      (∀ R ∈ Q.nodes, 0 ≤ u R) ∧ Q.apply u ≤ e ∧
      ∀ R ∈ Q.nodes, ∀ V, DI.Slice s A.box V → ∀ χ, Phase A.total χ →
        u R < ‖cavg V.support (fun z => g (R.R.site z) * χ z)‖ →
        ∃ i, ‖cavg V.support (fun z => g (R.R.site z) * χ z)‖ - u R ≤
          l * ‖cavg V.support (fun z => v i (R.R.site z) * χ z)‖ := by
  obtain ⟨m,u,⟨n,c,v,hc,hv,hm⟩,hu,hsl⟩ := hQ g hg
  refine ⟨n,v,u,?_,hv,?_,hu,?_⟩
  · have h0 : 0 ≤ ∑ i, ‖c i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
    linarith only [hc,h0]
  · intro R hR
    have h := hsl R hR (DH.whole A.box) (DH.whole_slice hs A.box)
      (fun x => wave (∑ i, (0:ℝ) * (x i : ℝ))) ⟨fun _ => 0,fun _ => rfl⟩
    exact (norm_nonneg _).trans h
  · intro R hR V hV χ hχ hpos
    have h1 := hsl R hR V hV χ hχ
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
    exact mixture_pick c _ hl (sub_pos.mpr hpos) hc (by linarith only [h2])

section atlas
variable (S : Atlas p w U) (call : Call p C δ w t I f U) (y : Center U)
variable {L ρ κ ε s s₁ b₀ e₁ e₂ l Cw : ℝ}

/-- The affine models with free sizes for the actual sampling rule. -/
theorem affine_models2 (hb₀ : budget p w ≤ b₀) (hE₀ : b₀^100 ≤ E p)
    (hκ : budget p w ≤ κ) (hEκ : κ^100 ≤ E p) (hs₁ : 100 ≤ s₁)
    (hss : s ≤ s₁/100)
    (hn : (((S.actualDensities call).atlas y).total:ℝ) ≤ s₁) (hsκ : s₁ ≤ κ)
    (hL : 1 ≤ L) (hρ : 0 < ρ) (hε : 0 < ε)
    (hbill : (4:ℝ)^((S.actualDensities call).atlas y).total *
      (exp (-κ) + exp (κ^60) * (2^I.n * (ρ * ρ))) ≤ (ε^2)^2)
    (he₁ : exp ((6+18*((S.actualDensities call).atlas y).total)*s₁) * (L * ε) +
      exp (-(s₁/100)) * L ≤ e₁)
    (he₂ : exp (((S.actualDensities call).atlas y).total*s) *
      (exp (b₀^23) * (1/(2*L)) + (1 + 1/ρ + L) * (2*tol p)) ≤ e₂)
    (hl : 2*(2*(1/ρ^2) + 1/ρ) ≤ l) :
    AffineModels2 (S.draw call y) s (κ^60) l (2*(e₁+e₂)) := by
  intro g hg
  have hr (x) (hx : x ∈ I.sites) : |(g x).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (hg x hx)
  have hi (x) (hx : x ∈ I.sites) : |(g x).im| ≤ 1 :=
    (Complex.abs_im_le_norm _).trans (hg x hx)
  have hL0 : 0 < L := lt_of_lt_of_le one_pos hL
  obtain ⟨X⟩ := affine2_exists ((S.actualDensities call).atlas y) (r:=κ^60) hL0 hρ hr
  obtain ⟨Y⟩ := affine2_exists ((S.actualDensities call).atlas y) (r:=κ^60) hL0 hρ hi
  obtain ⟨u,hu,h₁⟩ := affine_on_atoms2 S call y hb₀ hE₀ hκ hEκ hs₁ hss hn hsκ hL hρ hε hbill
    he₁ he₂ hr X
  obtain ⟨v,hv,h₂⟩ := affine_on_atoms2 S call y hb₀ hE₀ hκ hEκ hs₁ hss hn hsκ hL hρ hε hbill
    he₁ he₂ hi Y
  refine ⟨affinePair2 X Y,fun Q => u Q + v Q,affine_mixture2 X Y hρ hl,?_,?_⟩
  · rw [Rule.add]
    linarith only [hu,hv]
  intro R hR V hV χ hχ
  exact (affine_complex_slice2 X Y R V χ).trans
    (add_le_add (h₁ R hR V hV χ hχ) (h₂ R hR V hV χ hχ))

/-- DS section 4 up to formula (7) for the actual sampling rule, with free
sizes. -/
theorem affine_partner_piece2 (hb₀ : budget p w ≤ b₀) (hE₀ : b₀^100 ≤ E p)
    (hκ : budget p w ≤ κ) (hEκ : κ^100 ≤ E p) (hs₁ : 100 ≤ s₁)
    (hss : s ≤ s₁/100)
    (hn : (((S.actualDensities call).atlas y).total:ℝ) ≤ s₁) (hsκ : s₁ ≤ κ)
    (hL : 1 ≤ L) (hρ : 0 < ρ) (hε : 0 < ε)
    (hbill : (4:ℝ)^((S.actualDensities call).atlas y).total *
      (exp (-κ) + exp (κ^60) * (2^I.n * (ρ * ρ))) ≤ (ε^2)^2)
    (he₁ : exp ((6+18*((S.actualDensities call).atlas y).total)*s₁) * (L * ε) +
      exp (-(s₁/100)) * L ≤ e₁)
    (he₂ : exp (((S.actualDensities call).atlas y).total*s) *
      (exp (b₀^23) * (1/(2*L)) + (1 + 1/ρ + L) * (2*tol p)) ≤ e₂)
    (hl : 2*(2*(1/ρ^2) + 1/ρ) ≤ l) (hs100 : 100 ≤ s)
    (hlC : l ≤ Cw) (hrC : exp (κ^60) ≤ Cw)
    (g : Pt I.n → ℂ) (hg : ∀ x ∈ I.sites, ‖g x‖ ≤ 1) :
    ∃ (n : ℕ) (ξ : Fin n → Fin I.n → ℝ) (q : Fin n → ℕ)
      (u : Drawn ((S.actualDensities call).atlas y) → ℝ),
      (n:ℝ) ≤ l ∧
      (∀ i, 0 < q i ∧ (q i:ℝ) ≤ exp (κ^60)) ∧
      (∀ R ∈ (S.draw call y).nodes, 0 ≤ u R) ∧
      (S.draw call y).apply u ≤ 2*(e₁+e₂) ∧
      ∀ R ∈ (S.draw call y).nodes,
      ∀ V, DI.Slice s ((S.actualDensities call).atlas y).box V →
      ∀ χ, Phase ((S.actualDensities call).atlas y).total χ →
        u R < ‖cavg V.support (fun z => g (R.R.site z) * χ z)‖ →
        ∃ i, ∀ (M : ℕ) (Q : Parts.Plan V (q i) M),
          (((S.actualDensities call).atlas y).total:ℝ)/M +
              Cw * (16 * ((S.actualDensities call).atlas y).total / M) <
            (‖cavg V.support (fun z => g (R.R.site z) * χ z)‖ - u R) / Cw →
          ∃ x ∈ Q.starts,
            (‖cavg V.support (fun z => g (R.R.site z) * χ z)‖ - u R) / Cw -
                (((S.actualDensities call).atlas y).total:ℝ)/M -
                Cw * (16 * ((S.actualDensities call).atlas y).total / M) ≤
              ‖cavg (Q.piece x).support
                (fun z => wave (∑ j, ξ i j * (R.R.site z j : ℝ)) * χ z)‖ := by
  have hl0 : 0 < l := lt_of_lt_of_le (by positivity) hl
  have hCw : 0 < Cw := lt_of_lt_of_le hl0 hlC
  obtain ⟨n,v,u,hn',hv,hu0,hu,hs⟩ := affine_partner_atom2
    (affine_models2 S call y hb₀ hE₀ hκ hEκ hs₁ hss hn hsκ hL hρ hε hbill he₁ he₂ hl)
    hs100 hl0 g hg
  have hv' : ∀ i, ∃ (τ χ' : Pt I.n → ℂ),
      Twist ((S.actualDensities call).atlas y) (κ^60) τ ∧ Phase I.n χ' ∧
        ∀ x, v i x = τ x * χ' x := hv
  choose τ χ' hτ hχ' he using hv'
  have hθ : ∀ i, ∃ θ : Fin I.n → ℝ, ∀ x, χ' i x = wave (∑ j, θ j * (x j : ℝ)) := hχ'
  choose ξ hξ using hθ
  have hr : (0:ℝ) ≤ κ^60 := by positivity
  have hfreeze := fun i => twist_part_atlas S call y (hτ i) hr
  choose q hq0 hq1 hLq using hfreeze
  refine ⟨n,ξ,q,u,hn',fun i => ⟨hq0 i,hq1 i⟩,hu0,hu,?_⟩
  intro R hR V hV χ hχ hpos
  obtain ⟨i,hi⟩ := hs R hR V hV χ hχ hpos
  refine ⟨i,fun M Q hloss => ?_⟩
  have hcav : cavg V.support (fun z => v i (R.R.site z) * χ z) =
      cavg V.support (fun z => τ i (R.R.site z) * (χ' i (R.R.site z) * χ z)) :=
    cavg.congr (fun z _ => by rw [he i (R.R.site z),mul_assoc])
  have ha : (‖cavg V.support (fun z => g (R.R.site z) * χ z)‖ - u R) / Cw ≤
      ‖cavg V.support (fun z => τ i (R.R.site z) * (χ' i (R.R.site z) * χ z))‖ := by
    rw [← hcav,div_le_iff₀' hCw]
    exact hi.trans (mul_le_mul_of_nonneg_right hlC (norm_nonneg _))
  have hg' : ∀ z ∈ V.support, ‖χ' i (R.R.site z) * χ z‖ ≤ 1 := by
    intro z _
    rw [norm_mul,(hχ' i).unit,hχ.unit,mul_one]
  have htot : (0:ℝ) ≤ 16 * ((S.actualDensities call).atlas y).total / M := by positivity
  have hloss' : (((S.actualDensities call).atlas y).total:ℝ)/M +
      exp (κ^60) * (16 * ((S.actualDensities call).atlas y).total / M) ≤
      (((S.actualDensities call).atlas y).total:ℝ)/M +
      Cw * (16 * ((S.actualDensities call).atlas y).total / M) :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_right hrC htot)
  obtain ⟨x,hx,hfin⟩ := hLq i M V Q s hV R hR
    (fun z => χ' i (R.R.site z) * χ z) hg' (lt_of_le_of_lt hloss' (lt_of_lt_of_le hloss ha))
  refine ⟨x,hx,?_⟩
  have e : cavg (Q.piece x).support (fun z => χ' i (R.R.site z) * χ z) =
      cavg (Q.piece x).support
        (fun z => wave (∑ j, ξ i j * (R.R.site z j : ℝ)) * χ z) :=
    cavg.congr (fun z _ => by rw [hξ i (R.R.site z)])
  rw [← e]
  linarith only [hfin,ha,hloss']

/-- `affine_partner_piece2` with its last clause written as `PieceModel`. -/
theorem affine_partner_model2 (hb₀ : budget p w ≤ b₀) (hE₀ : b₀^100 ≤ E p)
    (hκ : budget p w ≤ κ) (hEκ : κ^100 ≤ E p) (hs₁ : 100 ≤ s₁)
    (hss : s ≤ s₁/100)
    (hn : (((S.actualDensities call).atlas y).total:ℝ) ≤ s₁) (hsκ : s₁ ≤ κ)
    (hL : 1 ≤ L) (hρ : 0 < ρ) (hε : 0 < ε)
    (hbill : (4:ℝ)^((S.actualDensities call).atlas y).total *
      (exp (-κ) + exp (κ^60) * (2^I.n * (ρ * ρ))) ≤ (ε^2)^2)
    (he₁ : exp ((6+18*((S.actualDensities call).atlas y).total)*s₁) * (L * ε) +
      exp (-(s₁/100)) * L ≤ e₁)
    (he₂ : exp (((S.actualDensities call).atlas y).total*s) *
      (exp (b₀^23) * (1/(2*L)) + (1 + 1/ρ + L) * (2*tol p)) ≤ e₂)
    (hl : 2*(2*(1/ρ^2) + 1/ρ) ≤ l) (hs100 : 100 ≤ s)
    (hlC : l ≤ Cw) (hrC : exp (κ^60) ≤ Cw)
    (g : Pt I.n → ℂ) (hg : ∀ x ∈ I.sites, ‖g x‖ ≤ 1) :
    ∃ (n : ℕ) (ξ : Fin n → Fin I.n → ℝ) (q : Fin n → ℕ)
      (u : Drawn ((S.actualDensities call).atlas y) → ℝ),
      (n:ℝ) ≤ l ∧
      (∀ i, 0 < q i ∧ (q i:ℝ) ≤ exp (κ^60)) ∧
      (∀ R ∈ (S.draw call y).nodes, 0 ≤ u R) ∧
      (S.draw call y).apply u ≤ 2*(e₁+e₂) ∧
      ∀ R ∈ (S.draw call y).nodes,
        PieceModel ((S.actualDensities call).atlas y).box R.R.site g s Cw
          (u R) ξ q :=
  affine_partner_piece2 S call y hb₀ hE₀ hκ hEκ hs₁ hss hn hsκ hL hρ hε hbill he₁ he₂ hl hs100
    hlC hrC g hg

end atlas

end DX
end FourTerm
