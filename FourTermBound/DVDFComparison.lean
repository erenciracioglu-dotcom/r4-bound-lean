module

public import FourTermBound.DVDFControl
public import FourTermBound.DVDFEvent
public import FourTermBound.DVOnSameSlice

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing DE.Branch
namespace DF
variable {I J : Box} {n m d k N D q : ℕ} {a b c u : ℝ}
  {V : Progressions I.n} {o p : Pt I.n} {F : Test d k} {g : Orbit I.n d k}

open DI DI.Sample
attribute [local irreducible] npowRec

variable {U : Fin I.n → ℕ} {W : Progressions I.n} {A : Item}
  {f s r : Pt I.n → ℝ} {G : Orbit I.n A.d A.k}

variable {ask : ℕ → ℕ → Prop} {S : Progressions J.n} {t : ℕ}


/-- DF (3) on the 32-direction affine law and the exact site weights used
by DI. The full residue tree and its site inequalities are supplied. -/
def Comparison (D : ℕ) (c : ℝ) : Prop :=
  ∀ (I J : Box) (N : ℕ) (U : Fin I.n → ℕ) (S : Progressions J.n) (b : ℝ),
    (D:ℝ) ≤ b → Ranges I J N U b → b^5000000 ≤ log N →
    Settings I J N U S (scalarCost b) →
    ∀ (f : Pt I.n → ℝ) (A : Item) (G : Orbit I.n A.d A.k) (u : ℝ),
      (∀ x ∈ I.sites, 0 ≤ f x ∧ f x ≤ 1) → Data A.F b → exp (-scalarCost b) ≤ u → u ≤ 2 →
      (∀ V : Progressions I.n, Slice (scalarCost b ^ 15) I V →
        A.score V (fun x => f x-u) G ≤ exp (-(scalarCost b ^ 15))) →
      Control I b c u (fun x => f x * G.test A.F x) (G.test A.F) →
      ∀ W : DI.Sample.Path I.n J.n → ℝ, (∀ P, 0 ≤ W P ∧ W P ≤ 1) →
        (rule I J.n U).apply (fun P => W P *
          carried A G S (against I f ((1+c)*u)) P) ≤ exp (-(3*scalarCost b))

theorem Comparison.event (df : Comparison D c)
    (hD : (D:ℝ) ≤ b) (hc : 0 < c) (hc' : c ≤ 1)
    (h : Ranges I J N U b) (hl : b^5000000 ≤ log N)
    (hs : Settings I J N U S (scalarCost b))
    (hf : ∀ x ∈ I.sites, 0 ≤ f x ∧ f x ≤ 1) (hg : Data A.F b)
    (hu : exp (-scalarCost b) ≤ u) (hu' : u ≤ 2)
    (ha : ∀ V : Progressions I.n, Slice (scalarCost b ^ 15) I V →
        A.score V (fun x => f x-u) G ≤ exp (-(scalarCost b ^ 15))) :
    (rule I J.n U).prob (fun P => exp (-scalarCost b) <
      carried A G S (against I f ((1+c)*u)) P) ≤ exp (-scalarCost b) := by
  have he := (prepare h hl hf hg ha).control h.large hc hc' hu
  exact scalar_event _ _ (by linarith only [h.large,cost_grows h.large])
    (df I J N U S b hD h hl hs f A G u hf hg hu hu' ha he)

end DF
end FourTerm
