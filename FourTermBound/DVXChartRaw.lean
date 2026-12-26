module

public import FourTermBound.DVXChartProduct
public import FourTermBound.DVXChartShape
public import FourTermBound.DVRawReading

@[expose] public section

/-!
# The raw form of the output of a window of a chart

Written by Claude (step C7 for `SampleContacts`, the chart instance of
`window_product`). For a chart `A`, a window `Z` of it and a sample `Dr`,
the product form of step C6 on a block `V` in the coordinates of the chart
is exactly the raw form `evalPoint` of the note on the samples: there are a
right factor `Lr : Right Z` (its denominator is
`step ^ 2 * (2 * (denominator S * commonQ R * q))`) and factors
`G : Factors Z.outputs` such that at every point of the block the
reassembled product equals `evalPoint Dr Z Lr G y`, and both parts of the
left factor `leftAt Z G (Mark.atSample A y)` are bounded by an exponential
divided by four. The cap of the denominator is a hypothesis here (`hcap`);
`denominator_bound` bounds the denominator by an exponential. The block `V`
is a variable: nothing relates it to the progression of the window yet, and
the list of middle maps is not treated here.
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
open DN DN.Groups DI.Sample DT

/-- A real number as a nonzero scale times its quotient by the scale. -/
lemma scale_div (Ts x : ℝ) (hT : Ts ≠ 0) : x = Ts * (x / Ts) := by
  rw [mul_comm,div_mul_cancel₀ _ hT]

variable {p d : ℕ} {w : ℝ} {I : Box} {U : Fiber I d} {A : Chart p w U}

section chart
variable (Z : Window A) (Dr : Drawn A) {m m' : ℕ}
  (σ : Fin (m + m') ≃ Fin ((I.n + 32 + DS.rest p A.a) + (A.large.n + A.small.n)))
  (V : Progressions ((I.n + 32 + DS.rest p A.a) + (A.large.n + A.small.n)))
  {g : Orbit ((I.n + 32 + DS.rest p A.a) + (A.large.n + A.small.n)) Z.item.d Z.item.k}
  {Φ : AffSite I.n ((I.n + 32 + DS.rest p A.a) + (A.large.n + A.small.n))} {b : ℝ}
  {K₀ : Vec Z.item.d →ₗ[ℝ] Vec Z.item.d} {q : ℕ} {L : ℝ} {gs : Orbit I.n Z.item.d Z.item.k}
  (D₀ : DJ.Expansion Z.item.F (b^2)) (a₁ : Pt I.n → ℝ)
  (T₀ : DH.Top Z.item.F (Signal.hidden D₀ V.support (fun y => a₁ (Φ.eval y)) g.X g.Z)
    (Groups.head (restrict V σ)).box L gs K₀ q
    (keepPath (Φ.perm σ) (Groups.head (restrict V σ)) (Groups.tail (restrict V σ)).base)
    (keepOrbit (permOrbit g σ) (Groups.head (restrict V σ))
      (Groups.tail (restrict V σ)).base))
  {Bd Lz : ℝ} (hb : 100 ≤ b) (hf : Data Z.item.F b) (hl : b ≤ L) (hk : DH.Param K₀ L)
  (hz : 1 + ∑ t : Fin m', (V.step:ℝ) * V.len (σ (Fin.natAdd m t)) ≤ exp Lz)
  (hL : 2*L + Lz ≤ Bd) (hLz : Lz + 1 ≤ Bd) (hL1 : L + 1 ≤ Bd)
  (hdim : ((Z.item.d + Z.item.k * (m' + 1) : ℕ) : ℝ) ≤ 12*Bd)
  (S : DK.Frame (Z.item.d + Z.item.k * (m' + 1)))
  (ξ : Fin (Z.item.d + Z.item.k * (m' + 1)) → Fin I.n → ℝ)
  (wf : Fin (Z.item.d + Z.item.k * (m' + 1)) → Pt m') {Ls : ℝ}
  (R : ∀ j, Phase.Parts (Groups.head (restrict V σ)).box Ls (rowEquation σ V T₀ S ξ wf j))

/-- The reassembled product of a window of a chart is the raw form
`evalPoint` at every point of the block, with a bounded left factor. -/
theorem chart_raw (hΦ : ∀ y, Φ.eval y = Dr.R.site y)
    (ρ : Fin m' ≃ Fin (A.large.n + A.small.n))
    (hσ : ∀ t, σ (Fin.natAdd m t) = Fin.natAdd (I.n + 32 + DS.rest p A.a) (ρ t))
    (c : Vec (Z.item.d + Z.item.k * (m' + 1)))
    {Bs Rg H₁ H₂ : ℝ} (hLs : 0 ≤ Ls) (hn : (m:ℝ) ≤ Ls)
    (hm : ((Z.item.d + Z.item.k * (m' + 1) : ℕ) : ℝ) ≤ Bs) (hg : S.good Bs) (hBs : 0 ≤ Bs)
    (hc : Bounded c 1) (hR1 : Lz ≤ Rg) (hR2 : L ≤ Rg)
    (hR3 : Bd + (Bs + (2*((Z.item.d + Z.item.k * (m' + 1) : ℕ) : ℝ)*Bs +
      (3*Ls + Lz + 1)) + 1) ≤ Rg)
    (hR4 : 2*L + 2*Lz ≤ Rg) (hH₁ : 8*(Rg+1) ≤ H₁) (hH₂ : 8*H₁ ≤ H₂)
    (hcap : ((V.step ^ 2 * (2 * (Signal.Selection.denominator S * Phase.commonQ R * q)) : ℕ)
      : ℝ) ≤ DS.leftPrice p w) :
    ∃ (Lr : Right Z) (G : DS.Factors Z.outputs),
      Lr.q = V.step ^ 2 * (2 * (Signal.Selection.denominator S * Phase.commonQ R * q)) ∧
      ∀ y ∈ V.support,
        (windowCoords σ V T₀ hb hf hl hk (fun _ => le_rfl) hz hL hLz hL1 hdim).reassemble
            (fun y => Signal.Selection.inverse S (agreeE σ V T₀ S ξ wf R y) +
              windowConst σ V T₀ y + asReal (windowShift σ V D₀ a₁ T₀ y))
            (fun y => Signal.Selection.inverse S (-agreeY Φ ξ y))
            (fun y => Signal.Selection.inverse S (agreeN σ V T₀ S ξ wf R y)) c y =
          Segment.evalPoint Dr Z Lr G y ∧
        (Bounded (Segment.leftAt Z G (Segment.Mark.atSample A y)).1 (exp H₂/4) ∧
          Bounded (Segment.leftAt Z G (Segment.Mark.atSample A y)).2 (exp H₂/4)) := by
  obtain ⟨El,Em,X,Y,h⟩ := chart_product (n₁ := I.n) (n₂ := 32) (n₃ := DS.rest p A.a)
    (l := A.large.n) (s := A.small.n) σ V D₀ a₁ T₀ hb hf hl hk hz hL hLz hL1 hdim S ξ wf R
    ρ hσ ((T p : ℕ) : ℝ) c hLs hn hm hg hBs hc hR1 hR2 hR3 hR4 hH₁ hH₂
  have hq : 0 < V.step ^ 2 * (2 * (Signal.Selection.denominator S * Phase.commonQ R * q)) :=
    Nat.mul_pos (pow_pos V.positive 2) (Nat.mul_pos two_pos (Nat.mul_pos
      (Nat.mul_pos (Signal.Selection.denominator_pos S) (Phase.common_pos R)) T₀.positive))
  refine ⟨⟨_,hq,hcap,X,Y⟩,⟨El,Em⟩,rfl,fun y hy => ?_⟩
  have hT : ((T p : ℕ) : ℝ) ≠ 0 := (time_pos p).ne'
  have h1 : ∀ i : Fin (I.n + 32),
      (y (Fin.castAdd (A.large.n + A.small.n) (Fin.castAdd (DS.rest p A.a) i)) : ℝ) =
        ((T p : ℕ) : ℝ) * Fin.append (Segment.Mark.atSample A y).s
          (Segment.Mark.atSample A y).e i := by
    intro i
    cases i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      exact scale_div _ _ hT
    | right i =>
      rw [Fin.append_right]
      exact scale_div _ _ hT
  have h2 : ∀ i : Fin (DS.rest p A.a),
      (y (Fin.castAdd (A.large.n + A.small.n) (Fin.natAdd (I.n + 32) i)) : ℝ) =
        ((T p : ℕ) : ℝ) * (Segment.Mark.atSample A y).t i :=
    fun i => scale_div _ _ hT
  obtain ⟨hid,hbd⟩ := h y hy _ _ h1 h2
  have e3 : asReal (fun j : Fin (A.large.n + A.small.n) =>
      y (Fin.natAdd (I.n + 32 + DS.rest p A.a) j)) =
      DS.Return.labels (S := Z.setup) (Segment.Mark.atSample A y).u
        (Segment.Mark.atSample A y).v :=
    label_split (I.n + 32 + DS.rest p A.a) A.large.n A.small.n y
  refine ⟨hid.trans ?_,bounded_of_eq ?_ hbd⟩
  · rw [e3,hΦ y]
    rfl
  · rw [e3]
    rfl

end chart

end DX
end FourTerm
