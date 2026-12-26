module

public import FourTermBound.DVPartnerOptions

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

namespace Offers
open Catalogue Pairs
variable {s : Finset (ScalarPartner n)}

def provided (J : Box) (b : ℝ) (A : DI.Item) (w : Pt n → ℝ)
    (s : Finset (ScalarPartner n)) (P : DI.Sample.Path n J.n) :=
  ∃ (g : Orbit J.n A.d A.k) (D : DJ.Expansion A.F (b^2)),
    exp (-b) ≤ A.score (whole J) (w ∘ site P) g ∧
    ∀ u ∈ Signal.active D J.sites (w ∘ site P) g.X g.Z (Signal.cutoff b),
      ∃ a ∈ s, Nonempty (a.Factor u A.F.G J (rowLevel b) P g)

lemma row_large (hb : 100 ≤ b) : 3*b ≤ rowLevel b := by
  apply le_trans _ (pow_le_pow_right₀ (by linarith only [hb] : 1 ≤ b) (by decide : 2 ≤ 1500))
  nlinarith only [hb]

attribute [local irreducible] npowRec in
lemma provided.covered (hb : 100 ≤ b) (hf : Data A.F b) (h : Small s b)
    (hp : provided J b A w s P) : Covered J b A w (options A.d A.k s b) P := by
  obtain ⟨g,D,he,ht⟩ := hp
  obtain ⟨S,hs,hS,hk,ha⟩ := active_frame D (w ∘ site P) g J.sites
  have hh (i : Fin A.k) : ∃ a ∈ s,
      i ∉ S.free → Nonempty (a.Factor (S.M i) A.F.G J (rowLevel b) P g) := by
    by_cases hi : i ∈ S.free
    · obtain ⟨a,hu⟩ := h.present
      exact ⟨a,hu,fun h' => (h' hi).elim⟩
    obtain ⟨a,hu,hv⟩ := ht (S.M i) (ha i hi)
    exact ⟨a,hu,fun _ => hv⟩
  choose a hu hv using hh
  have hc : b^10 ≤ rowLevel b := pow_le_pow_right₀ (by linarith only [hb] : 1 ≤ b) (by decide)
  refine ⟨⟨Bundle.total a,Bundle.group a S⟩,
    mem_image.mpr ⟨(S,a),mem_product.mpr ⟨hs,tuples_mem.mpr hu⟩,rfl⟩,?_⟩
  exact Bundle.cover (a:=a) (S:=S) (D:=D)
    (fun i j => (hS i j).trans (exp_monotone hc)) (law_height hf (row_large hb))
    (fun i => h.law (a i) (hu i)) he hk hv

lemma listed {R₀ : Rule (DI.Sample.Path n J.n)} (hb : 100 ≤ b) (hf : Data A.F b)
    (h : Small s b) (hp : exp (-(listCost b)) ≤ R₀.prob (provided J b A w s)) :
    Listed J R₀ b A w :=
  ⟨options A.d A.k s b,h.option_count _ hb hf.central,h.size_bound _ hb hf.central,
    hp.trans (Rule.prob_mono fun _ _ he => provided.covered hb hf h he)⟩

end Offers

def ScalarInput (D : ℕ) : Prop :=
  ∀ (I J : Box) (N : ℕ) (U : Fin I.n → ℕ) (b : ℝ),
    0 < I.n → (D:ℝ) ≤ b → Ranges I J N U b →
    ∀ (w : Pt I.n → ℝ) (A : DI.Item), Input I w → Data A.F b →
      exp (-b) ≤ (rule I J.n U).prob (observed J w b A) →
      ∃ s : Finset (ScalarPartner I.n), Offers.Small s b ∧
        exp (-(listCost b)) ≤ (rule I J.n U).prob (Offers.provided J b A w s)

theorem ScalarInput.listed (h : ScalarInput D) : ListedInput D := by
  intro I J N U b hi hd hr w A hw hf hp
  obtain ⟨s,hs,hq⟩ := h I J N U b hi hd hr w A hw hf hp
  exact Offers.listed hr.large hf hs hq

end DH
end FourTerm
