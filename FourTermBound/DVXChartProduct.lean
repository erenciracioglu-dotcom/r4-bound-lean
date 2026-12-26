module

public import FourTermBound.DVXWindowProductBound
public import FourTermBound.DVXMarkNumbering
public import FourTermBound.DVXLabelNumbering
public import FourTermBound.DVXFrozenLabels

@[expose] public section

/-!
# The product form of a window in the variables of the raw form

Written by Claude (step C7 for `SampleContacts`, towards the chart instance).
The block has `(n₁ + n₂ + n₃) + (l + s)` coordinates: three groups of long
variables and two groups of labels, as in a chart (`first`, `extra`,
`paired`, then the labels of the large and of the small group). The frozen
variables of the renaming `σ` are the labels, in the order given by an
equivalence `ρ`. Then `window_product_bounded`, with the numberings
`labelEquiv`, `markEquiv` and the scale `markScale`, reads:

* the left factor is evaluated at `append xt (append xp lab)`, where `xp`
  and `xt` are the first two groups and the third group of long coordinates
  divided by a scale `Ts`, and `lab` are the labels (the argument of
  `Factors.value` in the raw form);
* the middle factor is evaluated at the site and the labels (`middleMap`);
* the numerators of the rational point are evaluated at `DQ.args` of the
  long coordinates and the two groups of labels (`numerator`, `centralNum`).

The left factor keeps its bound. Still in the variables of step C6 on the
left-hand side; no object of a chart occurs here.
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

variable {n m m' d k n₁ n₂ n₃ l s : ℕ}

variable {F : Test d k} {K₀ : Vec d →ₗ[ℝ] Vec d} {q : ℕ} {L : ℝ} {gs : Orbit n d k}

section window
variable (σ : Fin (m + m') ≃ Fin ((n₁ + n₂ + n₃) + (l + s)))
  (V : Progressions ((n₁ + n₂ + n₃) + (l + s)))
  {g : Orbit ((n₁ + n₂ + n₃) + (l + s)) d k}
  {Φ : AffSite n ((n₁ + n₂ + n₃) + (l + s))} {b : ℝ} (D₀ : DJ.Expansion F (b^2))
  (a₁ : Pt n → ℝ)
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

/-- The product form of a window with the left factor at the scaled long
coordinates and the labels, the middle factor at the site and the labels,
and the numerators of the rational point at `DQ.args` of the long
coordinates and the labels. -/
theorem chart_product (ρ : Fin m' ≃ Fin (l + s))
    (hσ : ∀ t, σ (Fin.natAdd m t) = Fin.natAdd (n₁ + n₂ + n₃) (ρ t)) (Ts : ℝ)
    (c : Vec (d + k * (m' + 1)))
    {Bs Rg H₁ H₂ : ℝ} (hLs : 0 ≤ Ls) (hn : (m:ℝ) ≤ Ls)
    (hm : ((d + k * (m' + 1) : ℕ) : ℝ) ≤ Bs) (hg : S.good Bs) (hBs : 0 ≤ Bs)
    (hc : Bounded c 1) (hR1 : Lz ≤ Rg) (hR2 : L ≤ Rg)
    (hR3 : Bd + (Bs + (2*((d + k * (m' + 1) : ℕ) : ℝ)*Bs + (3*Ls + Lz + 1)) + 1) ≤ Rg)
    (hR4 : 2*L + 2*Lz ≤ Rg) (hH₁ : 8*(Rg+1) ≤ H₁) (hH₂ : 8*H₁ ≤ H₂) :
    ∃ (El : DS.Factor (n₃ + (n₁ + n₂ + (l + s))) d k) (Em : DS.Factor (n + (l + s)) d k)
      (X : Fin d → DQ.Line (DQ.Args (n₁ + n₂ + n₃) s l))
      (Y : Fin k → DQ.Quadric (DQ.Args (n₁ + n₂ + n₃) s l)),
      ∀ y ∈ V.support, ∀ (xp : Vec (n₁ + n₂)) (xt : Vec n₃),
        (∀ i, (y (Fin.castAdd (l + s) (Fin.castAdd n₃ i)) : ℝ) = Ts * xp i) →
        (∀ i, (y (Fin.castAdd (l + s) (Fin.natAdd (n₁ + n₂) i)) : ℝ) = Ts * xt i) →
        (windowCoords σ V T₀ hb hf hl hk (fun _ => le_rfl) hz hL hLz hL1 hdim).reassemble
            (fun y => Signal.Selection.inverse S (agreeE σ V T₀ S ξ wf R y) +
              windowConst σ V T₀ y + asReal (windowShift σ V D₀ a₁ T₀ y))
            (fun y => Signal.Selection.inverse S (-agreeY Φ ξ y))
            (fun y => Signal.Selection.inverse S (agreeN σ V T₀ S ξ wf R y)) c y =
          F.G.prod
            (F.G.prod
              (El.eval (Fin.append xt (Fin.append xp
                (asReal (fun j : Fin (l + s) => y (Fin.natAdd (n₁ + n₂ + n₃) j))))))
              (Em.eval (Fin.append (asReal (Φ.eval y))
                (asReal (fun j : Fin (l + s) => y (Fin.natAdd (n₁ + n₂ + n₃) j))))))
            (DQ.pair
              (V.step ^ 2 * (2 * (Signal.Selection.denominator S * Phase.commonQ R * q)))
              (fun i => (X i).eval
                (DQ.args (fun i : Fin (n₁ + n₂ + n₃) => y (Fin.castAdd (l + s) i))
                  (fun i : Fin s => y (Fin.natAdd (n₁ + n₂ + n₃) (Fin.natAdd l i)))
                  (fun i : Fin l => y (Fin.natAdd (n₁ + n₂ + n₃) (Fin.castAdd s i)))))
              (fun j => (Y j).eval
                (DQ.args (fun i : Fin (n₁ + n₂ + n₃) => y (Fin.castAdd (l + s) i))
                  (fun i : Fin s => y (Fin.natAdd (n₁ + n₂ + n₃) (Fin.natAdd l i)))
                  (fun i : Fin l => y (Fin.natAdd (n₁ + n₂ + n₃) (Fin.castAdd s i)))))) ∧
        (Bounded (El.eval (Fin.append xt (Fin.append xp
            (asReal (fun j : Fin (l + s) => y (Fin.natAdd (n₁ + n₂ + n₃) j)))))).1
            (exp H₂/4) ∧
          Bounded (El.eval (Fin.append xt (Fin.append xp
            (asReal (fun j : Fin (l + s) => y (Fin.natAdd (n₁ + n₂ + n₃) j)))))).2
            (exp H₂/4)) := by
  obtain ⟨El,Em,X,Y,h⟩ := window_product_bounded σ V D₀ a₁ T₀ hb hf hl hk hz hL hLz hL1
    hdim S ξ wf R (labelEquiv (n₁ + n₂ + n₃) s l) (markEquiv n₁ n₂ n₃ (l + s))
    (markScale n₁ n₂ n₃ (l + s) Ts) c hLs hn hm hg hBs hc hR1 hR2 hR3 hR4 hH₁ hH₂
  refine ⟨El,reindexFactor Em (blockEquiv n ρ) (fun _ => 1),X,Y,
    fun y hy xp xt h1 h2 => ?_⟩
  obtain ⟨hid,hbd⟩ := h y hy
    (Fin.append xt (Fin.append xp
      (asReal (fun j : Fin (l + s) => y (Fin.natAdd (n₁ + n₂ + n₃) j)))))
    (mark_point y xp xt _ h1 h2 (fun _ => rfl))
  have e1 : (reindexFactor Em (blockEquiv n ρ) (fun _ => 1)).eval
      (Fin.append (asReal (Φ.eval y))
        (asReal (fun j : Fin (l + s) => y (Fin.natAdd (n₁ + n₂ + n₃) j)))) =
      Em.eval (Fin.append (asReal (Φ.eval y))
        (asReal (fun t => y (σ (Fin.natAdd m t))))) := by
    have e0 : (fun t => y (σ (Fin.natAdd m t))) =
        fun t => y (Fin.natAdd (n₁ + n₂ + n₃) (ρ t)) := by
      funext t
      rw [hσ t]
    rw [reindex_block,e0]
    rfl
  refine ⟨hid.trans ?_,hbd⟩
  rw [e1,← labelEquiv_args (n₁ + n₂ + n₃) s l y]

end window

end DX
end FourTerm
