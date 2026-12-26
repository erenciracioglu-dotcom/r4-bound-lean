module

public import FourTermBound.DVXAffineReturn
public import FourTermBound.DVScalarModels

@[expose] public section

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
variable {r s : ℝ} {g g₁ g₂ : Pt I.n → ℂ} {l₁ l₂ : ℝ}

lemma Phase.star {n : ℕ} {χ : Pt n → ℂ} (h : Phase n χ) : Phase n (fun x => conj (χ x)) := by
  obtain ⟨θ,hθ⟩ := h
  refine ⟨fun i => -θ i,fun x => ?_⟩
  show conj (χ x) = wave (∑ i, -θ i * (x i : ℝ))
  rw [hθ x,← wave.neg]
  congr 1
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun i _ => (neg_mul _ _).symm

lemma TwistPhase.enlarge {u : Pt I.n → ℂ} (h : TwistPhase A r u) (hrs : r ≤ s) :
    TwistPhase A s u := by
  obtain ⟨τ,χ,hτ,hχ,he⟩ := h
  exact ⟨τ,χ,hτ.enlarge hrs,hχ,he⟩

lemma TwistPhase.conjugate {u : Pt I.n → ℂ} (h : TwistPhase A r u) :
    TwistPhase A r (fun x => conj (u x)) := by
  obtain ⟨τ,χ,hτ,hχ,he⟩ := h
  refine ⟨fun x => conj (τ x),fun x => conj (χ x),hτ.conjugate,hχ.star,fun x => ?_⟩
  show conj (u x) = conj (τ x) * conj (χ x)
  rw [he x,map_mul]

/-- An affine DP expansion: a finite combination of site twists times
exponential phases in the site variables. We count the number of terms as
well as the total absolute coefficient weight. -/
def AffineMixture (A : Chart p w U) (r l : ℝ) (g : Pt I.n → ℂ) : Prop :=
  ∃ (m : ℕ) (c : Fin m → ℂ) (u : Fin m → Pt I.n → ℂ),
    (m:ℝ)+(∑ i, ‖c i‖) ≤ l ∧ (∀ i, TwistPhase A r (u i)) ∧ ∀ x, g x = ∑ i, c i * u i x

lemma AffineMixture.pack {ι : Type} [Fintype ι] (c : ι → ℂ) (u : ι → Pt I.n → ℂ)
    (hc : (Fintype.card ι:ℝ)+(∑ i, ‖c i‖) ≤ s) (ht : ∀ i, TwistPhase A r (u i))
    (he : ∀ x, g x = ∑ i, c i * u i x) : AffineMixture A r s g := by
  let e := (Fintype.equivFin ι).symm
  refine ⟨_,c ∘ e,u ∘ e,?_,fun i => ht (e i),?_⟩
  · simp only [Function.comp_apply,e.sum_comp (fun i => ‖c i‖)]
    exact hc
  intro x
  exact (he x).trans (e.sum_comp (fun i => c i * u i x)).symm

lemma AffineMixture.pair (h₁ : AffineMixture A r l₁ g₁) (h₂ : AffineMixture A r l₂ g₂)
    (z : ℂ) (hz : ‖z‖ = 1) (hs : l₁+l₂ ≤ s) :
    AffineMixture A r s (fun x => g₁ x + z*g₂ x) := by
  obtain ⟨m,c,u,hc,hu,he⟩ := h₁
  obtain ⟨n,e,v,hd,hv,hf⟩ := h₂
  apply AffineMixture.pack (Sum.elim c (fun i => z*e i)) (Sum.elim u v)
  · simp only [Fintype.card_sum,Fintype.card_fin,Nat.cast_add,Fintype.sum_sum_type,
      Sum.elim_inl,Sum.elim_inr,norm_mul,hz,one_mul]
    linarith only [hc,hd,hs]
  · rintro (i|i)
    · exact hu i
    · exact hv i
  intro x
  simp only [he x,hf x,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,mul_sum,mul_assoc]

section real
variable {a₀ : Pt I.n → ℝ} (D : Affine A b a₀)

def affineModel (D : Affine A b a₀) (x : Pt I.n) : ℂ := ↑(sumAt (rate b) D.g x)

theorem affine_expansion (hb : 100 ≤ b) :
    AffineMixture A (b^10000) (exp (b^9001)) (affineModel D) := by
  choose u z hu hz he using fun i => (D.atoms i).expand
  apply AffineMixture.pack
    (Sum.elim (fun i => (rate b:ℂ)*(z i/2)) (fun i => (rate b:ℂ)*(conj (z i)/2)))
    (Sum.elim u (fun i x => conj (u i x)))
  · have hc (i) : ‖conj (z i)‖ = 1 := by rw [RCLike.norm_conj,hz]
    simp only [Fintype.card_sum,Fintype.card_fin,Nat.cast_add,Fintype.sum_sum_type,
      Sum.elim_inl,Sum.elim_inr,atom_price (hz _),atom_price (hc _),
      sum_const,card_univ,nsmul_eq_mul]
    linarith only [D.complex_price hb]
  · rintro (i|i)
    · exact (hu i).enlarge (fits_budget hb)
    · exact (hu i).conjugate.enlarge (fits_budget hb)
  intro x
  simp only [affineModel,sumAt,Complex.ofReal_sum,Complex.ofReal_mul,he,
    Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,mul_add,sum_add_distrib,mul_assoc]

end real

section complex
variable (X : Affine A b (fun x => (g x).re)) (Y : Affine A b (fun x => (g x).im))

def affinePair (X : Affine A b (fun x => (g x).re)) (Y : Affine A b (fun x => (g x).im))
    (x : Pt I.n) := affineModel X x + Complex.I*affineModel Y x

lemma affine_decomposition (x : Pt I.n) :
    g x - affinePair X Y x =
      (↑((g x).re-sumAt (rate b) X.g x):ℂ) +
      Complex.I*(↑((g x).im-sumAt (rate b) Y.g x):ℂ) := by
  rw [affinePair,affineModel,affineModel,Complex.ofReal_sub,Complex.ofReal_sub]
  linear_combination -(Complex.re_add_im (g x))

lemma affine_mixture (hb : 100 ≤ b) :
    AffineMixture A (b^10000) (exp (b^10000)) (affinePair X Y) :=
  (affine_expansion X hb).pair (affine_expansion Y hb) _ Complex.norm_I (pair_price hb)

lemma affine_complex_ambient (hb : 100 ≤ b) {τ χ : Pt I.n → ℂ} (ht : Twist A b τ)
    (hχ : Phase I.n χ) :
    ‖cavg I.sites (fun x => τ x * χ x * (g x - affinePair X Y x))‖ ≤ exp (-(b^2)) := by
  have he (x : Pt I.n) : τ x * χ x * (g x - affinePair X Y x) =
      τ x * χ x * ↑((g x).re-sumAt (rate b) X.g x) +
      Complex.I*(τ x * χ x * ↑((g x).im-sumAt (rate b) Y.g x)) := by
    rw [affine_decomposition,mul_add,mul_left_comm (τ x * χ x) Complex.I]
  rw [cavg.congr (fun x _ => he x),cavg.add,cavg.mul]
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_I,one_mul]
  exact (add_le_add (affine_ambient X hb ht hχ) (affine_ambient Y hb ht hχ)).trans
    (sum_errors hb (by decide) (by decide))

lemma affine_complex_slice (Q : Drawn A) (V : Progressions A.total) (χ : Pt A.total → ℂ) :
    ‖cavg V.support (fun z => (g (Q.R.site z)-affinePair X Y (Q.R.site z)) * χ z)‖ ≤
      ‖cavg V.support (fun z =>
        (((g (Q.R.site z)).re - sumAt (rate b) X.g (Q.R.site z) : ℝ) : ℂ) * χ z)‖ +
      ‖cavg V.support (fun z =>
        (((g (Q.R.site z)).im - sumAt (rate b) Y.g (Q.R.site z) : ℝ) : ℂ) * χ z)‖ := by
  have he (z : Pt A.total) : (g (Q.R.site z)-affinePair X Y (Q.R.site z)) * χ z =
      (((g (Q.R.site z)).re - sumAt (rate b) X.g (Q.R.site z) : ℝ) : ℂ) * χ z +
      Complex.I * ((((g (Q.R.site z)).im - sumAt (rate b) Y.g (Q.R.site z) : ℝ) : ℂ) * χ z) := by
    rw [affine_decomposition,add_mul,mul_assoc]
  rw [cavg.congr (fun z _ => he z),cavg.add,cavg.mul]
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_I,one_mul]

end complex

/-- DP (1)-(2) at `j = 2`, with an explicit function bounding the pointwise
supremum over slices and over exponential phases in the lifted variables
before taking the expectation over paths, and the ambient estimate against
twists times site phases. -/
def AffineModels (Q : Rule (Drawn A)) (b : ℝ) : Prop :=
  ∀ g : Pt I.n → ℂ, (∀ x ∈ I.sites, ‖g x‖ ≤ 1) →
    ∃ (m : Pt I.n → ℂ) (u : Drawn A → ℝ),
      AffineMixture A (b^10000) (exp (b^10000)) m ∧
      (∀ τ χ, Twist A b τ → Phase I.n χ →
        ‖cavg I.sites (fun x => τ x * χ x * (g x-m x))‖ ≤ exp (-(b^2))) ∧
      Q.apply u ≤ exp (-(b^2)) ∧
      ∀ R ∈ Q.nodes, ∀ V, DI.Slice b A.box V → ∀ χ, Phase A.total χ →
        ‖cavg V.support (fun z => (g (R.R.site z)-m (R.R.site z)) * χ z)‖ ≤ u R

section atlas
variable (S : Atlas p w U) (call : Call p C δ w t I f U) (y : Center U)

/-- The affine models of DP for the actual sampling rule of the atlas. -/
theorem affine_models (hb : budget p w ≤ b) (hE : b^10000 ≤ E p) :
    AffineModels (S.draw call y) b := by
  intro g hg
  have hr (x) (hx : x ∈ I.sites) : |(g x).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (hg x hx)
  have hi (x) (hx : x ∈ I.sites) : |(g x).im| ≤ 1 :=
    (Complex.abs_im_le_norm _).trans (hg x hx)
  obtain ⟨X⟩ := affine_exists ((S.actualDensities call).atlas y) b hr
  obtain ⟨Y⟩ := affine_exists ((S.actualDensities call).atlas y) b hi
  have hl := S.reference.big.trans ((budget_ge p w).trans hb)
  obtain ⟨u,hu,h₁⟩ := affine_on_atoms S call y hb hE hr X
  obtain ⟨v,hv,h₂⟩ := affine_on_atoms S call y hb hE hi Y
  refine ⟨affinePair X Y,fun Q => u Q + v Q,affine_mixture X Y hl,
    fun _ _ ht hχ => affine_complex_ambient X Y hl ht hχ,?_,?_⟩
  · rw [Rule.add]
    exact (add_le_add hu hv).trans (sum_errors hl (by decide) (by decide))
  intro R hR V hV χ hχ
  exact (affine_complex_slice X Y R V χ).trans
    (add_le_add (h₁ R hR V hV χ hχ) (h₂ R hR V hV χ hχ))

end atlas

end DX
end FourTerm
