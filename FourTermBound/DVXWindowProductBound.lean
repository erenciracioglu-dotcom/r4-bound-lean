module

public import FourTermBound.DVXWindowProduct
public import FourTermBound.DVXWindowLeftBound

@[expose] public section

/-!
# The product form of a window with the bound of its left factor

Written by Claude (step C7 for `SampleContacts`, parts C7a and C7b).
`window_product_bounded` is `window_product` with one more conclusion for the
same left factor `El`: at every point of the block both parts of its value
are bounded by an exponential divided by four (`window_left_bound_at`). This
is the condition `values` of `RawBounds` for one window at one sample, in
the variables of step C6, with the sizes `Bs`, `Rg`, `H₁`, `H₂` free under
explicit conditions.
-/

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DX
open DN DN.Groups DI.Sample

variable {n m m' d k N : ℕ}

/-- A bound of both parts of a point, carried along an equality. -/
lemma bounded_of_eq {x y : Signal.Pair d k} {r : ℝ} (e : x = y)
    (h : Bounded y.1 r ∧ Bounded y.2 r) : Bounded x.1 r ∧ Bounded x.2 r :=
  e ▸ h

variable {F : Test d k} {K₀ : Vec d →ₗ[ℝ] Vec d} {q : ℕ} {L : ℝ} {gs : Orbit n d k}

section window
variable (σ : Fin (m + m') ≃ Fin N) (V : Progressions N) {g : Orbit N d k}
  {Φ : AffSite n N} {b : ℝ} (D₀ : DJ.Expansion F (b^2)) (a₁ : Pt n → ℝ)
  (T₀ : DH.Top F (Signal.hidden D₀ V.support (fun y => a₁ (Φ.eval y)) g.X g.Z)
    (Groups.head (restrict V σ)).box L gs K₀ q
    (keepPath (Φ.perm σ) (Groups.head (restrict V σ)) (Groups.tail (restrict V σ)).base)
    (keepOrbit (permOrbit g σ) (Groups.head (restrict V σ))
      (Groups.tail (restrict V σ)).base))
  {Bd Lz : ℝ} (hb : 100 ≤ b) (hf : Data F b) (hl : b ≤ L) (hk : DH.Param K₀ L)
  (hz : 1 + ∑ t : Fin m', (V.step:ℝ) * V.len (σ (Fin.natAdd m t)) ≤ exp Lz)
  (hL : 2*L + Lz ≤ Bd) (hLz : Lz + 1 ≤ Bd) (hL1 : L + 1 ≤ Bd)
  (hdim : ((d + k * (m' + 1) : ℕ) : ℝ) ≤ 12*Bd)
  (S : DK.Frame (d + k * (m' + 1)))
  (ξ : Fin (d + k * (m' + 1)) → Fin n → ℝ) (wf : Fin (d + k * (m' + 1)) → Pt m')
  {Ls : ℝ}
  (R : ∀ j, Phase.Parts (Groups.head (restrict V σ)).box Ls (rowEquation σ V T₀ S ξ wf j))

/-- The reassembled product of a window as a product of a left factor, a
middle factor and a rational right factor, with both parts of the left
factor bounded by an exponential divided by four. -/
theorem window_product_bounded {ι : Type} [Fintype ι] (τ : ι ≃ Fin N) {a : ℕ}
    (τl : Fin N ≃ Fin a) (lam : Vec N) (c : Vec (d + k * (m' + 1)))
    {Bs Rg H₁ H₂ : ℝ} (hLs : 0 ≤ Ls) (hn : (m:ℝ) ≤ Ls)
    (hm : ((d + k * (m' + 1) : ℕ) : ℝ) ≤ Bs) (hg : S.good Bs) (hBs : 0 ≤ Bs)
    (hc : Bounded c 1) (hR1 : Lz ≤ Rg) (hR2 : L ≤ Rg)
    (hR3 : Bd + (Bs + (2*((d + k * (m' + 1) : ℕ) : ℝ)*Bs + (3*Ls + Lz + 1)) + 1) ≤ Rg)
    (hR4 : 2*L + 2*Lz ≤ Rg) (hH₁ : 8*(Rg+1) ≤ H₁) (hH₂ : 8*H₁ ≤ H₂) :
    ∃ (El : DS.Factor a d k) (Em : DS.Factor (n + m') d k) (X : Fin d → DQ.Line ι)
      (Y : Fin k → DQ.Quadric ι),
      ∀ y ∈ V.support, ∀ Xl : Vec a, (∀ i, (y i : ℝ) = lam i * Xl (τl i)) →
        (windowCoords σ V T₀ hb hf hl hk (fun _ => le_rfl) hz hL hLz hL1 hdim).reassemble
            (fun y => Signal.Selection.inverse S (agreeE σ V T₀ S ξ wf R y) +
              windowConst σ V T₀ y + asReal (windowShift σ V D₀ a₁ T₀ y))
            (fun y => Signal.Selection.inverse S (-agreeY Φ ξ y))
            (fun y => Signal.Selection.inverse S (agreeN σ V T₀ S ξ wf R y)) c y =
          F.G.prod
            (F.G.prod (El.eval Xl)
              (Em.eval (Fin.append (asReal (Φ.eval y))
                (asReal (fun t => y (σ (Fin.natAdd m t)))))))
            (DQ.pair
              (V.step ^ 2 * (2 * (Signal.Selection.denominator S * Phase.commonQ R * q)))
              (fun i => (X i).eval (fun r => y (τ r)))
              (fun j => (Y j).eval (fun r => y (τ r)))) ∧
        (Bounded (El.eval Xl).1 (exp H₂/4) ∧ Bounded (El.eval Xl).2 (exp H₂/4)) := by
  obtain ⟨El,hEl⟩ := actual_factor V σ
    (leftOrbit (J := (Groups.head (restrict V σ)).box) F.G
      (topRounded (topShift T₀)) (topComposed (topShift T₀)) (topShift T₀).e q K₀
      ((topShift T₀).θ 0) S R (fun j => cornerValue σ V Φ (ξ j))
      (fun j => frozenCoef σ Φ (ξ j)) c) τl lam
  obtain ⟨Em,hEm⟩ := window_middle_factor σ V D₀ a₁ T₀ hb hf hl hk hz hL hLz hL1 hdim S ξ
  obtain ⟨X,Y,hXY⟩ := window_right σ V D₀ a₁ T₀ hb hf hl hk hz hL hLz hL1 hdim S ξ wf R τ
  refine ⟨El,Em,X,Y,fun y hy Xl hX => ⟨?_,?_⟩⟩
  · rw [hEl y hy Xl hX,
      ← window_left σ V D₀ a₁ T₀ hb hf hl hk hz hL hLz hL1 hdim S ξ wf R c y,
      ← hEm y hy,← hXY y hy]
    exact (Law.assoc F.G _ _ _).symm
  · exact bounded_of_eq (hEl y hy Xl hX)
      (window_left_bound_at σ V D₀ a₁ T₀ hf hl hk hz hL S ξ wf R c hy hLs hn hm hg hBs hc
        hR1 hR2 hR3 hR4 hH₁ hH₂)

end window

end DX
end FourTerm
