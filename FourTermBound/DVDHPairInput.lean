module

public import FourTermBound.DVPairToCommon
public import FourTermBound.DVMergingBudget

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


open DK
variable {R : System d f}

namespace Pairs
open Cluster
variable {Q : Pairs n A.d A.k f} {C : ℝ}

def paired (J : Box) (b L : ℝ) (A : DI.Item) (w : Pt n → ℝ)
    (Q : Pairs n A.d A.k f) (P : DI.Sample.Path n J.n) :=
  ∃ (g₀ : Orbit J.n A.d A.k) (D : DJ.Expansion A.F (b^2)),
    exp (-b) ≤ A.score (whole J) (w ∘ site P) g₀ ∧
    Q.Matched A.F.G (Signal.hidden D J.sites (w ∘ site P) g₀.X g₀.Z) J L P g₀

theorem paired.available (A₀ : Resolution Q.allRows B) (hv : Q.Valid A.F.G L)
    (hr : Room J A.d A.k f L B C) (h : paired J b L A w Q P) :
    Cluster.available J b C A w (Q.cluster A₀) P := by
  obtain ⟨g₀,D,he,hh⟩ := h
  obtain ⟨Z,hz⟩ := hh.solve hv (by linarith only [hr.one]) hr.double hr.stacked
  have hg := hv.geometry A₀ hr.one hr.count hr.partner hr.small
  exact ⟨g₀,D,he,hh.link A₀ hv hg hr.small hr.size hr.edges hz hr.slow hr.rat⟩

theorem sufficient (R₀ : Rule (DI.Sample.Path n J.n)) (hv : Q.Valid A.F.G L)
    (hr : Room J A.d A.k f L B C) (hp : exp (-L) ≤ R₀.prob (paired J b L A w Q)) :
    ∃ T : Cluster n A.d A.k f, T.Valid A.F.G C ∧
      exp (-C) ≤ R₀.prob (Cluster.available J b C A w T) := by
  obtain ⟨A₀⟩ := Resolution.build hr.one hr.target hr.partner hv.height hr.sectionCost
  have hg := hv.geometry A₀ hr.one hr.count hr.partner hr.small
  exact ⟨Q.cluster A₀,hg.raise hr.final,(exp_monotone (neg_le_neg (hr.small.trans hr.final))).trans
    (hp.trans (Rule.prob_mono fun _ _ h => paired.available A₀ hv hr h))⟩

end Pairs

open Pairs
def PairInput (D : ℕ) : Prop :=
  ∀ (I J : Box) (N : ℕ) (U : Fin I.n → ℕ) (b : ℝ),
    0 < I.n → (D:ℝ) ≤ b → Ranges I J N U b →
    ∀ (w : Pt I.n → ℝ) (A : DI.Item), Input I w → Data A.F b →
      exp (-b) ≤ (rule I J.n U).prob (observed J w b A) →

      ∃ (f : ℕ) (Q : Pairs I.n A.d A.k f), (f:ℝ) ≤ b^400 ∧
        Q.Valid A.F.G (pairCost b) ∧
        exp (-(pairCost b)) ≤ (rule I J.n U).prob (paired J b (pairCost b) A w Q)

theorem PairInput.common (h : PairInput D) : CommonInput D := by
  intro I J N U b hi hd hr w A hw hf hp
  obtain ⟨f,Q,ha,hv,hq⟩ := h I J N U b hi hd hr w A hw hf hp
  obtain ⟨T,ht,he⟩ := sufficient _ hv (room hr hf ha) hq
  exact ⟨f,T,ha,ht,he⟩

end DH
end FourTerm
