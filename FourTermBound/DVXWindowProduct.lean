module

public import FourTermBound.DVXWindowLeft
public import FourTermBound.DVXWindowRight
public import FourTermBound.DVXOrbitActual

@[expose] public section

/-!
# The reassembled product of a window in the raw form: three factors

Written by Claude (step C7 for `SampleContacts`, part a6 of the plan in the
work log). The reassembled product of `window_contact_shift`, with the
whole-number shift `windowShift`, is at every point `y` of the block a
product of three factors of the kind that the raw form of statement 4 asks
for (`window_product`):

* a left factor: one of Astra's factors `El`, the same for all points,
  evaluated at real variables `Xl` that give the coordinates of the point
  by `y i = lam i * Xl (τl i)` (a renumbering and fixed scales);
* a middle factor: one of Astra's factors `Em`, the same for all points,
  evaluated at the site of the point and at its frozen coordinates;
* a right factor: one rational point with denominator
  `step ^ 2 * (2 * (denominator of the pivots * common denominator * q))`
  and numerators that are lines and quadrics with whole-number coefficients
  at the coordinates of the point.

The identity is exact. Nothing is said here about the sizes of the factors.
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

/-- The reassembled product of a window, with the shift `windowShift`, as a
product of a left factor, a middle factor and a rational right factor. -/
theorem window_product {ι : Type} [Fintype ι] (τ : ι ≃ Fin N) {a : ℕ}
    (τl : Fin N ≃ Fin a) (lam : Vec N) (c : Vec (d + k * (m' + 1))) :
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
              (fun j => (Y j).eval (fun r => y (τ r)))) := by
  obtain ⟨El,hEl⟩ := actual_factor V σ
    (leftOrbit (J := (Groups.head (restrict V σ)).box) F.G
      (topRounded (topShift T₀)) (topComposed (topShift T₀)) (topShift T₀).e q K₀
      ((topShift T₀).θ 0) S R (fun j => cornerValue σ V Φ (ξ j))
      (fun j => frozenCoef σ Φ (ξ j)) c) τl lam
  obtain ⟨Em,hEm⟩ := window_middle_factor σ V D₀ a₁ T₀ hb hf hl hk hz hL hLz hL1 hdim S ξ
  obtain ⟨X,Y,hXY⟩ := window_right σ V D₀ a₁ T₀ hb hf hl hk hz hL hLz hL1 hdim S ξ wf R τ
  refine ⟨El,Em,X,Y,fun y hy Xl hX => ?_⟩
  rw [hEl y hy Xl hX,
    ← window_left σ V D₀ a₁ T₀ hb hf hl hk hz hL hLz hL1 hdim S ξ wf R c y,
    ← hEm y hy,← hXY y hy]
  exact (Law.assoc F.G _ _ _).symm

end window

end DX
end FourTerm
