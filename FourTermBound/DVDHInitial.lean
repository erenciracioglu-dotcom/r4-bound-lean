module

public import FourTermBound.DVDGMenu
public import FourTermBound.DVDHPartnerInput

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

open CX
variable {t : ℕ} {L B : ℝ} {H₀ : AddSubgroup (Vec k)}

open Signal.Selection
variable {g : Orbit n A.d A.k} {P : DI.Sample.Path n J.n}
  {K₀ : Vec t →ₗ[ℝ] Signal.Pair A.d A.k}
  {Φ : Finset (Vec n)} {θ : Pt J.n → Vec t}
  {H₁ : AddSubgroup (Vec A.k)}
  {W : Signal.Coordinates A.F H₁ J.sites b (firstCost b) (exp (-b)) t}
  {u : Pt t}

variable {R : Rule (DI.Sample.Path n J.n)}
  {T : OptionSet A J.n → DG.Series n} {hb : 100 ≤ b}

/-- DH after the top-degree relations have been used, before looking
at any significant row in the affine insertion variables. -/
def initial (J : Box) (b B : ℝ) (A : DI.Item) (w : Pt n → ℝ)
    (g : Orbit n A.d A.k) (K₀ : Vec t →ₗ[ℝ] Signal.Pair A.d A.k)
    (P : DI.Sample.Path n J.n) :=
  ∃ (g₀ : Orbit J.n A.d A.k) (D : DJ.Expansion A.F (b^2))
    (W : Signal.Coordinates A.F (Signal.hidden D J.sites (w ∘ site P) g₀.X g₀.Z)
      J.sites b B (exp (-b)) t) (θ : Pt J.n → Vec t),
    exp (-b) ≤ A.score (whole J) (w ∘ site P) g₀ ∧
    Shape W g P K₀ ∧ Phase.Coordinates θ ∧
    (∀ i ∈ J.sites, Signal.equivalent A.F (Signal.hidden D J.sites (w ∘ site P) g₀.X g₀.Z)
      (g₀.X i,g₀.Z i) (W.test.formula i (θ i)))

def Initial (D : ℕ) : Prop :=
  ∀ (I J : Box) (N : ℕ) (U : Fin I.n → ℕ) (b : ℝ),
    0 < I.n → (D:ℝ) ≤ b → Ranges I J N U b →
    ∀ (w : Pt I.n → ℝ) (A : DI.Item), Input I w → Data A.F b →
      exp (-b) ≤ (rule I J.n U).prob (observed J w b A) →
      ∃ (t : ℕ) (g : Orbit I.n A.d A.k) (K₀ : Vec t →ₗ[ℝ] Signal.Pair A.d A.k), (t:ℝ) ≤ 2*b ∧
        exp (-(firstCost b)) ≤ (rule I J.n U).prob
          (initial J b (firstCost b) A w g K₀)


lemma initial.supported (h : initial J b (firstCost b) A w g K₀ P)
    (hd : J.n = 32) (ht : (t:ℝ) ≤ 2*b) (hw : ∀ x, |w x| ≤ 1)
    (hc : complete J A g w hb R T) (hp : usable J A g w hb T P) :
    supported J b (firstCost b) (rowCost b) A w g K₀ (allFreq J A hb T) P := by
  obtain ⟨g₀,D,W,θ,hg,hs,ha,he⟩ := h
  exact ⟨g₀,D,W,θ,hg,hs,ha,he,hc.partners hd ht hw hp hs ha⟩

theorem Initial.partners (h : Initial D) (hl : DG.Linear D) : PartnerInput D := by
  intro I J N U b hi hd hr w A hw hf hp
  obtain ⟨t,g,K₀,ht,he⟩ := h I J N U b hi hd hr w A hw hf hp
  obtain ⟨T,hT⟩ := from_linear hl hi hd hr hw g (A:=A)
  refine ⟨t,g,K₀,allFreq J A hr.large T,ht,hT.card hr.dim hf,?_⟩
  apply (hT.discard hr.dim hf _ he).trans
  exact Rule.prob_mono (fun P _ hP => hP.1.supported hr.dim ht hw.1 hT hP.2)

theorem Initial.exchange (h : Initial D) (hl : DG.Linear D) : Exchange D :=
  (h.partners hl).exchange

end DH
end FourTerm
