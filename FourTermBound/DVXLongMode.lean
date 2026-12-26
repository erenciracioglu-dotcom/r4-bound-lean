module

public import FourTermBound.DVXLongDD
public import FourTermBound.DVApplyDD
public import FourTermBound.DVModeFactor

@[expose] public section

/-!
# The mode factor on a box with long sides of any dimension

Written by Claude (step C4 for `SampleContacts`). Astra's `DH.ModeFactor` and
`ModeFactor.provide` are stated for the sample boxes of DH
(`DI.Sample.Sides`). With `DD.factorization_long` the same proofs give them
for a box of any dimension at most `b^290` whose sides are all at least `N/2`.
Both statements are about a single path.
-/

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing
namespace DD
variable {d k m n f q D N : ℕ} {b r L B : ℝ} {I J : Box} {u : Pt k}
  {x y : Vec d} {G : Law d 1} {T : Vec d → ℂ}

open DH DI.Sample
variable {X : Line J.n d} {Z : Pt J.n → ℝ} {φ : Vec d → ℂ}

open Split

/-- DD on a paired vertical character for a box of dimension at most `b^290`
whose sides are all at least `N/2`, with `b^200000 ≤ log N`: the statement of
`DH.ModeFactor` without `DI.Sample.Sides`. -/
theorem mode_factor_long (hb : 100 ≤ b) (hJ : (J.n:ℝ) ≤ b^290)
    (hhalf : ∀ j, N ≤ 2*J.H j) (hl : b^200000 ≤ log N)
    (F : Test d k) (u : Pt k) (T : Vec d → ℂ)
    (g : Orbit J.n d k) (H : DG.Term n) (v : Pt 1)
    (V : Vec H.d → ℂ) (P : DI.Sample.Path n J.n)
    (hf : Data F b) (ht : DJ.Mode F (b^2) u T)
    (hh : Data H.F (b^289)) (hv : DJ.Mode H.F (b^289) v V)
    (hr : smallRow v (exp (10*b^290)))
    (he : exp (-(b^291)) ≤
      ‖DG.probeAverage J (DJ.modeValue H.g v V) P (DJ.modeValue g u T)‖) :
    Nonempty ((ScalarPartner.character H.F.G v H.g).Factor u F.G J
      (Pairs.rowLevel b) P g) := by
  have hm := dims hb hf hh
  have hp := (local_product ht hv).compact (product_budget hb hm)
  have hq := bounded_law hb hf hh ht hr
  have hc : exp (-(b^291)) ≤ ‖cavg J.sites (fun y =>
      reading (cut (Split.product T V)) (law F u H.F v) (slope g H.g P y + offset g H.g P)
        (phase g H.g P u v y))‖ := by
    simpa only [Split.exact g H.g P ht hv,DG.probeAverage] using he
  exact (factorization_long hb hJ hhalf hl _ _ _ _ _ hm hq (phase_poly g H.g P u v)
    hp hc).elim return_factor

end DD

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

open Offers DG
variable {T₀ : QuadSeries n} {E₀ : DJ.Expansion A.F (b^2)}

/-- `ModeFactor.provide` for a box of dimension at most `b^290` whose sides
are all at least `N/2`: if a small quadratic series covers `w` along the path
`P` for the modes of an expansion of the test, and the path is observed, then
every active row has a partner from the menu of the series with a factor. -/
theorem provide_long (hb : 100 ≤ b) (hJ : (J.n:ℝ) ≤ b^290)
    (hhalf : ∀ j, N ≤ 2*J.H j) (hl : b^200000 ≤ log N) (hf : Data A.F b)
    (hm : T₀.Small (b^289)) (hp : observed J w b A P)
    (hc : T₀.Covers J w A.F E₀ P (exp (-(b^15)))) :
    provided J b A w (Offers.menu T₀ b) P := by
  obtain ⟨g,hg⟩ := hp
  refine ⟨g,E₀,?_,fun u hu => ?_⟩
  · simpa only [DI.Item.score,whole_support] using hg
  obtain ⟨H,hH,v,V,hv,hr,he⟩ := hc.matchRow hb hm hu
  exact ⟨_,in_menu hH hr,DD.mode_factor_long hb hJ hhalf hl A.F u (E₀.T u) g H v V P
    hf (E₀.modes u (mem_filter.mp hu).1) (hm.data H hH) hv hr he⟩

end DH
end FourTerm
