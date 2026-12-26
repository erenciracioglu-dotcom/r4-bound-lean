module

public import FourTermBound.DVDHAssemble
public import FourTermBound.DVDHLimits
public import FourTermBound.DVDHIdentity
public import FourTermBound.DVPhaseChoice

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
  {W : Signal.Coordinates A.F H₁ J.sites b B (exp (-b)) t}
  {S : DK.Frame t} {o : Phase.Code n t}

def supported (J : Box) (b B L : ℝ) (A : DI.Item) (w : Pt n → ℝ)
    (g : Orbit n A.d A.k) (K₀ : Vec t →ₗ[ℝ] Signal.Pair A.d A.k)
    (Φ : Finset (Vec n)) (P : DI.Sample.Path n J.n) :=
  ∃ (g₀ : Orbit J.n A.d A.k) (D : DJ.Expansion A.F (b^2))
    (W : Signal.Coordinates A.F (Signal.hidden D J.sites (w ∘ site P) g₀.X g₀.Z)
      J.sites b B (exp (-b)) t) (θ : Pt J.n → Vec t),
    exp (-b) ≤ A.score (whole J) (w ∘ site P) g₀ ∧
    Shape W g P K₀ ∧ Phase.Coordinates θ ∧
    (∀ i ∈ J.sites, Signal.equivalent A.F (Signal.hidden D J.sites (w ∘ site P) g₀.X g₀.Z)
      (g₀.X i,g₀.Z i) (W.test.formula i (θ i))) ∧
    Phase.Partners (rowsAt W.test (w ∘ site P) θ) Φ L J θ (site P)

def selected (A : DI.Item) (g : Orbit n A.d A.k) (K₀ : Vec t →ₗ[ℝ] Signal.Pair A.d A.k)
    (o : Phase.Code n t) := adjusted A.F g K₀ o.frame o.value o.affine

lemma candidate (P : DI.Sample.Path n J.n) (o : Phase.Code n t) :
    Phase.Coordinates (o.value ∘ site P) := fun i =>
  (o.affine i).substitute (affine_site P)

lemma at_margin (hh : Limits b B L H r t J.n) (W : Signal.Coordinates F H₀ J.sites b B c t)
    (hs : S.good (11*W.test.cost)) : Margin W S L H := by
  refine ⟨hh.large,hh.count,hh.axes,fun i j => (hs i j).trans ?_,hh.room⟩
  exact exp_monotone hh.rows

lemma enough_rows (W : Signal.Coordinates F H₀ J.sites b B c t)
    (a : Pt J.n → ℝ) (θ : Pt J.n → Vec t) :
    rowsAt W.test a θ ⊆ Signal.band (12*B) t :=
  fun _ hu => (mem_filter.mp hu).1

theorem supported.one (hh : Limits b B L H r t J.n)
    (hs : supported J b B L A w g K₀ Φ P) :
    ∃ o ∈ Phase.book Φ (Signal.band (12*B) t), related A (whole J) b H w (selected A g K₀ o) P := by
  obtain ⟨g₀,D,W,θ,hg,hw,ha,ht,hp⟩ := hs
  obtain ⟨S,hb,hc⟩ := significant W.test (w ∘ site P) θ
  obtain ⟨o,ho,he,hv⟩ := hp.choose_code (enough_rows W _ _) hb
  obtain ⟨T⟩ := Phase.solve S (by linarith only [hh.large]) ha (candidate P o) hv
  refine ⟨o,ho,g₀,hg,?_⟩
  rw [whole_support,selected,he]
  exact Phase.match_contact S W ht hb T (fun _ hv' =>
    reassembled T hw (at_margin hh W hc) o.affine hv')

end DH
end FourTerm
