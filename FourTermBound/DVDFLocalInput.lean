module

public import FourTermBound.DVDFProjected
public import FourTermBound.DVDFCellReduction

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

open Mesh.Partition
variable {ω : DI.Sample.Path I.n J.n → ℝ}


/-- Estimate only on individual physical cells. A single modulus family
works on all cells for these fixed data. -/
def LocalInput (D : ℕ) (c : ℝ) : Prop :=
  ∀ (I J : Box) (N : ℕ) (U : Fin I.n → ℕ) (S : Progressions J.n) (b : ℝ),
    (D:ℝ) ≤ b → Ranges I J N U b → b^5000000 ≤ log N →
    Settings I J N U S (scalarCost b) →
    ∀ (f : Pt I.n → ℝ) (A : Item) (G : Orbit I.n A.d A.k) (u : ℝ),
      (∀ x ∈ I.sites, 0 ≤ f x ∧ f x ≤ 1) → Data A.F b → exp (-scalarCost b) ≤ u → u ≤ 2 →
      (∀ V : Progressions I.n, Slice (scalarCost b ^ 15) I V →
        A.score V (fun x => f x-u) G ≤ exp (-(scalarCost b ^ 15))) →
      Control I b c u (fun x => f x * G.test A.F x) (G.test A.F) →
      ∀ P : Mesh.Partition I (scalarCost b), (∀ x, Physical I b (P.block x)) →
      ∃ M, Fourier.Moduli (scalarCost b) M ∧
        ∀ X, Translate.Restricted U S (P.block X) M
          (fun x => f x * G.test A.F x - (1+c)*u*G.test A.F x) (scalarCost b)

lemma coeff_size (hc : 0 < c) (hc' : c ≤ 1) (hu : exp (-scalarCost b) ≤ u) (hu' : u ≤ 2) :
    0 ≤ (1+c)*u ∧ (1+c)*u ≤ 4 := by
  have hp := (exp_pos _).trans_le hu
  exact ⟨by positivity,by linarith only [mul_le_mul_of_nonneg_right hc' hp.le,hu']⟩

lemma test_size {e r : ℝ} (he : 0 ≤ e ∧ e ≤ r ∧ r ≤ 1)
    (ha : 0 ≤ a ∧ a ≤ 4) : |e-a*r| ≤ 4 := by
  have hr := he.1.trans he.2.1
  rw [abs_le]
  constructor
  · linarith only [he.1,mul_le_mul_of_nonneg_right ha.2 hr,he.2.2]
  linarith only [he.2.1,he.2.2,mul_nonneg ha.1 hr]

theorem LocalInput.projected (h : LocalInput D c) (hc : 0 < c) (hc' : c ≤ 1) :
    Projected D c := by
  intro I J N U S b hD hr hl hs f A G u hf hg hu hu' hV ht P hP ω hw
  obtain ⟨M,hm,he⟩ := h I J N U S b hD hr hl hs f A G u hf hg hu hu' hV ht P hP
  refine ⟨M,hm,?_⟩
  rw [Translate.score_linear]
  exact Translate.cell_reduction (hr.large.trans (cost_grows hr.large)) hm hs P
    (fun x hx => test_size (ht.1 x hx) (coeff_size hc hc' hu hu')) he hw

theorem LocalInput.comparison (h : LocalInput D c) (hc : 0 < c) (hc' : c ≤ 1) :
    Comparison D c := (h.projected hc hc').comparison hc hc'

end DF
end FourTerm
