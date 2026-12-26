module

public import FourTermBound.DVXWindowProductBound

@[expose] public section

/-!
# The middle factor of a window as a function of its data

Written by Claude (step C7 for `SampleContacts`, towards the list of middle
maps). `window_product` gives the middle factor by an existence statement.
The condition `middle` of `RawBounds` asks that the middle maps of all
points lie in one list, so the middle factor has to be a named function of
the data it depends on. `midFactor hi gs q S ξ c₀` is the factor of
`middle_factor`: it depends on the fixed pattern `gs`, the map `K₀` and the
denominator `q` of the inserted factor, the pivot frame `S`, the partner
frequencies `ξ` and the corner `c₀` of the block in the frozen directions.
`midMap hi gs q S ξ c₀ lab` is its value as a map of the site at the labels
`lab`. `window_product_mid` is `window_product_bounded` with this middle
factor.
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

variable {H₀ : AddSubgroup (Vec k)} {F : Test d k} {K₀ : Vec d →ₗ[ℝ] Vec d}

/-- The middle factor of `middle_factor`, as a function of its data. -/
def midFactor (hi : ∀ u v, F.G.cross (K₀ u) (K₀ v) ∈ H₀) (gs : Orbit n d k) (q : ℕ)
    (S : DK.Frame (d + k * (m' + 1))) (ξ : Fin (d + k * (m' + 1)) → Fin n → ℝ)
    (c₀ : Pt m') : DS.Factor (n + m') d k :=
  Classical.choose (middle_factor (q := q) hi gs S ξ c₀)

lemma midFactor_eval (hi : ∀ u v, F.G.cross (K₀ u) (K₀ v) ∈ H₀) (gs : Orbit n d k)
    (q : ℕ) (S : DK.Frame (d + k * (m' + 1))) (ξ : Fin (d + k * (m' + 1)) → Fin n → ℝ)
    (c₀ : Pt m') (i : Pt n) (lab : Pt m') :
    (midFactor hi gs q S ξ c₀).eval (Fin.append (asReal i) (asReal lab)) =
      F.G.prod (DH.pointAt gs i)
        ((stackInsertion (lab - c₀) q hi).J
          (Signal.Selection.inverse S (-siteVec ξ i))) :=
  Classical.choose_spec (middle_factor (q := q) hi gs S ξ c₀) i lab

/-- The middle map of a window at the labels `lab`: a map of the site. -/
def midMap (hi : ∀ u v, F.G.cross (K₀ u) (K₀ v) ∈ H₀) (gs : Orbit n d k) (q : ℕ)
    (S : DK.Frame (d + k * (m' + 1))) (ξ : Fin (d + k * (m' + 1)) → Fin n → ℝ)
    (c₀ lab : Pt m') : Pt n → Signal.Pair d k :=
  fun i => F.G.prod (DH.pointAt gs i)
    ((stackInsertion (lab - c₀) q hi).J (Signal.Selection.inverse S (-siteVec ξ i)))

lemma midFactor_map (hi : ∀ u v, F.G.cross (K₀ u) (K₀ v) ∈ H₀) (gs : Orbit n d k)
    (q : ℕ) (S : DK.Frame (d + k * (m' + 1))) (ξ : Fin (d + k * (m' + 1)) → Fin n → ℝ)
    (c₀ lab : Pt m') :
    (fun i : Pt n => (midFactor hi gs q S ξ c₀).eval (Fin.append (asReal i) (asReal lab))) =
      midMap hi gs q S ξ c₀ lab :=
  funext fun i => midFactor_eval hi gs q S ξ c₀ i lab

variable {q : ℕ} {L : ℝ} {gs : Orbit n d k}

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

/-- The middle piece of the reassembled product of a window is the factor
`midFactor` at the site and the frozen coordinates of the point. -/
theorem window_middle_mid {y : Pt N} (hy : y ∈ V.support) :
    F.G.prod ((windowCoords σ V T₀ hb hf hl hk (fun _ => le_rfl) hz hL hLz hL1 hdim).g y)
        (((windowCoords σ V T₀ hb hf hl hk (fun _ => le_rfl) hz hL hLz hL1
            hdim).direction y).J
          (Signal.Selection.inverse S (-agreeY Φ ξ y))) =
      (midFactor (topShift T₀).iso gs q S ξ (fun t => V.base (σ (Fin.natAdd m t)))).eval
        (Fin.append (asReal (Φ.eval y)) (asReal (fun t => y (σ (Fin.natAdd m t))))) := by
  refine (window_middle σ V D₀ a₁ T₀ hb hf hl hk hz hL hLz hL1 hdim S ξ hy).trans ?_
  rw [midFactor_eval,← frozenOffset_eq σ V hy]
  exact middleOrbit_at (topShift T₀).iso gs S ξ (Φ.eval y) (frozenOffset V σ y)

/-- `window_product_bounded` with the middle factor `midFactor`. -/
theorem window_product_mid {ι : Type} [Fintype ι] (τ : ι ≃ Fin N) {a : ℕ}
    (τl : Fin N ≃ Fin a) (lam : Vec N) (c : Vec (d + k * (m' + 1)))
    {Bs Rg H₁ H₂ : ℝ} (hLs : 0 ≤ Ls) (hn : (m:ℝ) ≤ Ls)
    (hm : ((d + k * (m' + 1) : ℕ) : ℝ) ≤ Bs) (hg : S.good Bs) (hBs : 0 ≤ Bs)
    (hc : Bounded c 1) (hR1 : Lz ≤ Rg) (hR2 : L ≤ Rg)
    (hR3 : Bd + (Bs + (2*((d + k * (m' + 1) : ℕ) : ℝ)*Bs + (3*Ls + Lz + 1)) + 1) ≤ Rg)
    (hR4 : 2*L + 2*Lz ≤ Rg) (hH₁ : 8*(Rg+1) ≤ H₁) (hH₂ : 8*H₁ ≤ H₂) :
    ∃ (El : DS.Factor a d k) (X : Fin d → DQ.Line ι) (Y : Fin k → DQ.Quadric ι),
      ∀ y ∈ V.support, ∀ Xl : Vec a, (∀ i, (y i : ℝ) = lam i * Xl (τl i)) →
        (windowCoords σ V T₀ hb hf hl hk (fun _ => le_rfl) hz hL hLz hL1 hdim).reassemble
            (fun y => Signal.Selection.inverse S (agreeE σ V T₀ S ξ wf R y) +
              windowConst σ V T₀ y + asReal (windowShift σ V D₀ a₁ T₀ y))
            (fun y => Signal.Selection.inverse S (-agreeY Φ ξ y))
            (fun y => Signal.Selection.inverse S (agreeN σ V T₀ S ξ wf R y)) c y =
          F.G.prod
            (F.G.prod (El.eval Xl)
              ((midFactor (topShift T₀).iso gs q S ξ
                  (fun t => V.base (σ (Fin.natAdd m t)))).eval
                (Fin.append (asReal (Φ.eval y))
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
  obtain ⟨X,Y,hXY⟩ := window_right σ V D₀ a₁ T₀ hb hf hl hk hz hL hLz hL1 hdim S ξ wf R τ
  refine ⟨El,X,Y,fun y hy Xl hX => ⟨?_,?_⟩⟩
  · rw [hEl y hy Xl hX,
      ← window_left σ V D₀ a₁ T₀ hb hf hl hk hz hL hLz hL1 hdim S ξ wf R c y,
      ← window_middle_mid σ V D₀ a₁ T₀ hb hf hl hk hz hL hLz hL1 hdim S ξ hy,← hXY y hy]
    exact (Law.assoc F.G _ _ _).symm
  · exact bounded_of_eq (hEl y hy Xl hX)
      (window_left_bound_at σ V D₀ a₁ T₀ hf hl hk hz hL S ξ wf R c hy hLs hn hm hg hBs hc
        hR1 hR2 hR3 hR4 hH₁ hH₂)

end window

end DX
end FourTerm
