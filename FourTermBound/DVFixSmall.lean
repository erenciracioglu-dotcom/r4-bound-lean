module

public import FourTermBound.DVAllowance

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Local
namespace Smoothing

variable {j n a l s h m k d : ℕ} {x y v c μ : ℝ}

/-- The integrand in DT (1), with the independent blocks ordered by their scales.
G u contains the affine and quadratic expressions after substituting u on the small axes. -/
def dtTerm (W : Vec j → Vec d → ℝ) (D : Fin k → Vec d) (H : Fin a → Pt d)
    (S : Vec a) (R : Blocks n a l) (V : Progressions n)
    (A : Fin h → Pt d) (M : Vec h) (L : Blocks s h l) (U : Progressions s)
    (F : Test m k) (G : Pt s → Joint j n m k) (q : ℕ) (r : Pt j) (t : Pt d) (v : ℝ)
    (b : Vec d) (i : Pt j) (z : Vec j) (c : ℝ) : ℝ :=
  if block b v ∧ (Matches q i r ∧ Matches q (integers b) t) then
    W z (arg b v) * (c * L.observe U M (linear A (integers b)) (fun u =>
      R.observe V S (linear H (integers b)) (fun w => (G u).atXY F i w
        (action D (integers b))))) else 0

variable {W : Vec j → Vec d → ℝ} {D : Fin k → Vec d} {H : Fin a → Pt d} {S : Vec a}
    {R : Blocks n a l} {V : Progressions n} {A : Fin h → Pt d} {M : Vec h}
    {L : Blocks s h l} {U : Progressions s} {F : Test m k} {G : Pt s → Joint j n m k}
    {q : ℕ} {r : Pt j} {t : Pt d} {e : Fin h → Vec d → ℝ}

lemma dt_price (b : Vec d) (i : Pt j) (z : Vec j) (hw : MaskBounds W (dtLip x))
    (hs : ∀ i, 0 < M i) (hm : massFactor M ≤ exp (x^100001))
    (hl : ∀ u, L.loads U M u ≤ exp (x^253))
    (he : block b v → ∀ i, e i (arg b v) = linear A (integers b) i / M i) :
    dtTerm W D H S R V A M L U F G q r t v b i z c ≤
      massFactor M * avg U.support (fun u =>
        jointTerm (withMask W M e (L.products u)) D H S R V F (G u) q r t x v b i z c) +
          smallCost x * indicator (block b v) := by
  have hprice := charge (c:=c) (block b v) (Matches q i r ∧ Matches q (integers b) t)
    (φ:=fun u => R.observe V S (linear H (integers b)) (fun w =>
      (G u).atXY F i w (action D (integers b))))
    (ψ:=fun u => exactMask M e (L.products u) (arg b v)) (hw.cap z (arg b v)) hs hm
    (hl (linear A (integers b))) (fun hb u => exactMask_value _ _ _ hs (he hb))
  by_cases h : block b v ∧ (Matches q i r ∧ Matches q (integers b) t) <;>
    simpa only [dtTerm,jointTerm,withMask,h,ite_true,ite_false] using hprice

theorem fix_small {I : Box} {P : Fin d → Quad I.n} {f : Pt I.n → ℝ} {g : ℝ}
    {W : Vec I.n → Vec d → ℝ} {G : Pt s → Joint I.n n m k} {r : Pt I.n}
    (hx : 100 ≤ x) (hy : x^100002 ≤ y) (hμ : exp (-y/2) ≤ μ) (hh : (h:ℝ) ≤ x)
    (hw : MaskBounds W (dtLip x)) (hs : ∀ i, 0 < M i) (hs' : ∀ i, M i ≤ exp (x^100000))
    (hl : ∀ u, L.loads U M u ≤ exp (x^253))
    (he : Coordinates I P A M e v) (hel : ∀ i, Lip (e i) (dtLip x))
    (hc : avg I.sites (fun i => indicator (block (value P i) v)) ≤ μ * exp (x^5))
    (ha : μ * exp (-(x^250)) ≤ avg I.sites (fun i =>
      dtTerm W D H S R V A M L U F G q r t v (value P i) i (normalized I i) (f i-g))) :
    ∃ (u : Pt s) (W' : Vec I.n → Vec d → ℝ), u ∈ U.support ∧ MaskBounds W' (earlyLip x) ∧
      exp (-y) < avg I.sites (fun i =>
        jointTerm W' D H S R V F (G u) q r t x v (value P i) i (normalized I i) (f i-g)) := by
  have hm := axis_exp hx hh hs' hs
  let W' := fun u => withMask W M e (L.products u)
  obtain ⟨u,hu,h⟩ := select_small
    (adjusted:=fun u i => jointTerm (W' u) D H S R V F (G u) q r t x v
      (value P i) i (normalized I i) (f i-g)) U.present hx hy hμ (factor_pos hs) hm hc ha
    (fun i hi => dt_price _ _ _ hw hs hm hl (he i hi))
  exact ⟨u,W' u,hu,withMask_regular _ hs hs' hel hx hh hw,h⟩

end Smoothing
end FourTerm
