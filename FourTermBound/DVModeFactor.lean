module

public import FourTermBound.DVScalarMenuBounds
public import FourTermBound.DVPairEachMode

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

/-- DD on a paired vertical character, with the central weight
of the ambient partner included in the scalar law. -/
def ModeFactor (D : ℕ) : Prop :=
  ∀ (J : Box) (N : ℕ) (b : ℝ), 100 ≤ b → (D:ℝ) ≤ b →
    Sides J N → b^200000 ≤ log N →
    ∀ (n d k : ℕ) (F : Test d k) (u : Pt k) (T : Vec d → ℂ)
      (g : Orbit J.n d k) (H : DG.Term n) (v : Pt 1)
      (V : Vec H.d → ℂ) (P : DI.Sample.Path n J.n),
      Data F b → DJ.Mode F (b^2) u T →
      Data H.F (b^289) → DJ.Mode H.F (b^289) v V → smallRow v (exp (10*b^290)) →
      exp (-(b^291)) ≤ ‖DG.probeAverage J (DJ.modeValue H.g v V) P (DJ.modeValue g u T)‖ →
      Nonempty ((ScalarPartner.character H.F.G v H.g).Factor u F.G J (Pairs.rowLevel b) P g)

open Offers DG
variable {T₀ : QuadSeries n} {E₀ : DJ.Expansion A.F (b^2)}

lemma ModeFactor.provide (h : ModeFactor D) (hb : 100 ≤ b) (hd : (D:ℝ) ≤ b)
    (hs : Sides J N) (hl : b^200000 ≤ log N) (hf : Data A.F b)
    (hm : T₀.Small (b^289)) (hp : observed J w b A P)
    (hc : T₀.Covers J w A.F E₀ P (exp (-(b^15)))) :
    provided J b A w (Offers.menu T₀ b) P := by
  obtain ⟨g,hg⟩ := hp
  refine ⟨g,E₀,?_,fun u hu => ?_⟩
  · simpa only [DI.Item.score,whole_support] using hg
  obtain ⟨H,hH,v,V,hv,hr,he⟩ := hc.matchRow hb hm hu
  exact ⟨_,in_menu hH hr,h J N b hb hd hs hl n A.d A.k A.F u (E₀.T u) g H v V P
    hf (E₀.modes u (mem_filter.mp hu).1) (hm.data H hH) hv hr he⟩

theorem ModeFactor.scalar (h : ModeFactor D) (hq : QuadraticSampling D) : ScalarInput D := by
  intro I J N U b hi hd hr w A hw hf hp
  let E := Signal.decomposition hr.large hf
  obtain ⟨T,hs,he⟩ := hq I J N U b hi hd hr w A hw hf E
  refine ⟨Offers.menu T b,menu_small hr.large hs,?_⟩
  exact (he.retain hr.large hp).trans (Rule.prob_mono fun _ _ hv =>
    h.provide hr.large hd hr.toSides hr.length hf hs hv.1 hv.2)

end DH
end FourTerm
