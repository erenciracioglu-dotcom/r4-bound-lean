module

public import FourTermBound.DVTableBudget
public import FourTermBound.DVRowInput

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DI.Sample DN DN.Menu DN.Parts DQ
namespace DH
variable {I J : Box} {m n d k q M N D : ℕ} {b H r c : ℝ}
    {F : Test d k} {A : DI.Item} {P : DI.Sample.Path n m} {S : Progressions m}
    {U : Fin I.n → ℕ} {w : Pt n → ℝ}

variable {f l p : ℕ} {L B : ℝ} {S₀ : DK.Frame k}
    {G : Law d k} {W : Law f k}



open Signal.Selection
variable {K₀ : Vec d →ₗ[ℝ] Vec d} {T : Vec f →ₗ[ℝ] Vec d} {M₀ : DK.Frame f}
  {P : DI.Sample.Path n J.n} {g₀ : Orbit J.n d k} {H₀ : AddSubgroup (Vec k)}


open Cluster
variable {w : Pt I.n → ℝ} {C : Cluster I.n A.d A.k f}

def CommonInput (D : ℕ) : Prop :=
  ∀ (I J : Box) (N : ℕ) (U : Fin I.n → ℕ) (b : ℝ),
    0 < I.n → (D:ℝ) ≤ b → Ranges I J N U b →
    ∀ (w : Pt I.n → ℝ) (A : DI.Item), Input I w → Data A.F b →
      exp (-b) ≤ (rule I J.n U).prob (observed J w b A) →
      ∃ (f : ℕ) (C : Cluster I.n A.d A.k f), (f:ℝ) ≤ b^400 ∧
        C.Valid A.F.G (commonCost b) ∧
        exp (-(commonCost b)) ≤ (rule I J.n U).prob (available J b (commonCost b) A w C)

lemma space_to_fit (hr : Ranges I J N U b) : 20*commonCost b ≤ log N := by
  have hb := hr.large
  have hu : commonCost b ≤ b*commonCost b := le_mul_of_one_le_left
    (by unfold commonCost; positivity) (by linarith only [hb])
  have hv : 10000*(b*commonCost b) ≤ b^200000 := factor_cost (i:=3600) hb (by decide)
  have hw : 0 ≤ commonCost b := by unfold commonCost; positivity
  linarith only [hu,hv,hw,hr.length]

theorem Cluster.divide (hr : Ranges I J N U b) (hf : (f:ℝ) ≤ b^400)
    (hC : C.Valid A.F.G (commonCost b))
    (hp : exp (-(commonCost b)) ≤ (rule I J.n U).prob (available J b (commonCost b) A w C)) :
    ∃ D₀ : Division C.M C.X, ∀ P ∈ (rule I J.n U).nodes, Cheap D₀ J (divisionCost b) P := by
  obtain ⟨hl,hd,hd',he,he'⟩ := site_room hr.large hr.dim_bound hf
  have ha := site_coefficients hr hC (by linarith only [hl]) (space_to_fit hr) hp
  obtain ⟨Z⟩ := ha.obtain_table (by linarith only [hl])
  exact ⟨Z.division,fun P hP =>
    Z.cheap hr.toSides (DI.Sample.supported.mp hP).1 hl hd hd' hC.plane he he'⟩

theorem CommonInput.rows (h : CommonInput D) : RowInput D := by
  intro I J N U b hi hd hr w A hw hf hp
  obtain ⟨f,C,hf',hC,hp'⟩ := h I J N U b hi hd hr w A hw hf hp
  obtain ⟨D₀,hD⟩ := Cluster.divide hr hf' hC hp'
  obtain ⟨hl,hn,hj⟩ := division_room hr
  have hh : commonCost b ≤ joinedCost b :=
    pow_le_pow_right₀ (by linarith only [hr.large]) (by decide)
  refine ⟨Common.v₀ D₀,C.S,C.center D₀,C.K,Cluster.fixed hC D₀ hh,?_⟩
  apply (exp_monotone (neg_le_neg hh)).trans
  exact hp'.trans (Rule.prob_mono fun P hP he =>
    use_division hC D₀ hr.toSides hl (hD P hP) hn hj he)

theorem CommonInput.principal (h : CommonInput D) : PrincipalInput D := h.rows.principal

end DH
end FourTerm
