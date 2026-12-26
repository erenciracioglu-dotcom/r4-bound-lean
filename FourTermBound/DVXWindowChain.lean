module

public import FourTermBound.DVXWindowTop

@[expose] public section

/-!
# Section 2 of the DS note for the block of a window, as one statement

Written by Claude (step C7 for `SampleContacts`, the assembly, first layer).
`window_top` joins `window_listed` and `sub_top` for the block of a window
of a chart: if the samples with a property `Wn` have weight at least `c`
under the sampling rule of a lift law, and the factor property of section 2
(`WindowFactors`) holds, then there are one fixed pair system `Q'`, one
fixed orbit `gs` on the sites and one fixed map `K₀` such that

* the samples that have `Wn` for an orbit matched with `Q'` keep an explicit
  share of the weight, and
* at every such sample the structure `Top` holds at the corner of the block,
  on the whole box of the kept variables of the block.

The box of section 2 is taken to be the box of the block (`Hs` is the list
of the lengths of the block in the kept directions), so that `SubMatched` is
`WinMatched`. Every numerical condition of `window_listed` and `sub_top` is
a hypothesis; those of `sub_top` that mention the number `f'` of partners
are asked for every `f'` up to the bound `(bm^35)^320` that `window_listed`
gives.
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
open DN DN.LiftLaw DP DT Cubes Cubes.Count DH
open DH.Offers DH.Catalogue DH.Cluster

variable {p d C : ℕ} {w t δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

/-- An admissible block is admissible at every larger scale. -/
theorem Slice.raise {b b' : ℝ} {J : Box} {V : Progressions J.n} (h : DI.Slice b J V)
    (hb : b ≤ b') : DI.Slice b' J V :=
  ⟨h.subset,h.step.trans (exp_le_exp.mpr hb),fun i =>
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg hb)) (Nat.cast_nonneg _)).trans
      (h.length i)⟩

section chart
variable {A : Chart p w U}

/-- Section 2 for the block of a window: one fixed pair system, one fixed
orbit and one fixed map, with `Top` at the corner of the block at every
matched sample. -/
theorem window_top (H : LiftLaw A) (call : Call p C δ w t I f U) (Z : Window A)
    (keep : Fin A.total → Prop) {a : Pt I.n → ℝ} {b bm L c : ℝ}
    (D : DJ.Expansion Z.item.F (b^2))
    (hW : WindowFactors (H.law call) bm (Signal.cutoff b) L keep a)
    (hbm : (10:ℝ)^600 ≤ bm) (hb0 : 0 ≤ b) (hb : b ≤ bm) (hBb : B p ≤ bm)
    (hL : 2 * bm^52500 ≤ L) (hF : Data Z.item.F bm)
    (Wn : Drawn A → Orbit A.total Z.item.d Z.item.k → Prop)
    (hc : 2 * exp (-(bm^2/2)) < c) (hp : c ≤ (H.law call).prob (fun R => ∃ g, Wn R g))
    {Bc Cc : ℝ}
    (hr : ∀ f' : ℕ, (f':ℝ) ≤ (bm^35)^320 →
      DH.Pairs.Room (Groups.head (restrict Z.V (frontEquiv keep))).box Z.item.d Z.item.k f'
        L Bc Cc)
    (j₀ : Fin (keptCount keep)) {N : ℕ} {L₂ Bd H₁ Bt bb c₂ lam ν : ℝ}
    (hCc : 10 ≤ Cc) (hN : 0 < N) (hn : 20*(Cc+1) ≤ log N)
    (hj : (N:ℝ) ≤ 4*DH.edge (Groups.head (restrict Z.V (frontEquiv keep))).box j₀)
    (hu : ∀ l : Fin I.n, N ≤
      ⌊A.half false (some (frontEquiv keep (Fin.castAdd (frozenCount keep) j₀))) /
        A.pitch l (some (frontEquiv keep (Fin.castAdd (frozenCount keep) j₀)))⌋₊)
    (hB : 100 ≤ bb) (hNb : log N ≤ bb)
    (hsize : exp (-(3*(Cc+1))) + 2*exp (-bb) + exp (14*bb*bb) * exp (-(P p^7)) < c₂)
    (hcard : ∀ f' : ℕ, (f':ℝ) ≤ (bm^35)^320 → exp Cc * c₂ <
      (c - 2 * exp (-(bm^2/2))) * exp (-(listCost (bm^35))) / 2 *
        exp (-(price Z.item.d f' Z.item.k L)) / 2)
    (hstep : ((Groups.head (restrict Z.V (frontEquiv keep))).step:ℝ) ≤ exp (Cc+1))
    (hL₂ : 8*(Cc+1) ≤ 7*L₂)
    (hNl : exp (-lam) *
      (A.sides (frontEquiv keep (Fin.castAdd (frozenCount keep) j₀)) : ℝ) ≤ N)
    (hν : exp (-ν) ≤
      A.half false (some (frontEquiv keep (Fin.castAdd (frozenCount keep) j₀))))
    (hc₀ : 2 * (keptCount keep:ℝ) * exp (lam + ν) ≤ exp L₂)
    (hnL : (I.n:ℝ) ≤ L₂) (hfL : (bm^35)^320 ≤ L₂)
    (he : L₂+(2*(bm^35)^320*L₂+22*L₂) ≤ Bd)
    (hr₂ : 4*(bm^35)^320*L₂+(bm^35)^320*(I.n*(7*L₂)) ≤ Bd)
    (hBd : Cc ≤ Bd)
    (hedge : ∀ i, exp (6*Bd) < DH.edge (Groups.head (restrict Z.V (frontEquiv keep))).box i)
    (hH₁ : 16*Bd ≤ H₁) (hCH : Cc ≤ H₁) (hBt : (4*(Z.item.k:ℝ)+2)*H₁ ≤ Bt) :
    ∃ (f' : ℕ) (Q' : DH.Pairs I.n Z.item.d Z.item.k f')
      (gs : Orbit I.n Z.item.d Z.item.k) (K₀ : Vec Z.item.d →ₗ[ℝ] Vec Z.item.d),
      (f':ℝ) ≤ (bm^35)^320 ∧ gs.X 0 = 0 ∧ Param K₀ H₁ ∧
      (c - 2 * exp (-(bm^2/2))) * exp (-(listCost (bm^35))) / 2 *
          exp (-(price Z.item.d f' Z.item.k L)) / 2 <
        (H.law call).prob (fun R => ∃ g, Wn R g ∧ WinMatched A L keep a Z.V D Q' R g) ∧
      ∀ (R : Drawn A) (g : Orbit A.total Z.item.d Z.item.k),
        WinMatched A L keep a Z.V D Q' R g → ∃ q : ℕ,
          Nonempty (Top Z.item.F (Signal.hidden D Z.V.support (a ∘ R.R.site) g.X g.Z)
            (Groups.head (restrict Z.V (frontEquiv keep))).box Bt gs K₀ q
            (keepPath ((siteOf R.R).perm (frontEquiv keep))
              (Groups.head (restrict Z.V (frontEquiv keep)))
              (Groups.tail (restrict Z.V (frontEquiv keep))).base)
            (keepOrbit (permOrbit g (frontEquiv keep))
              (Groups.head (restrict Z.V (frontEquiv keep)))
              (Groups.tail (restrict Z.V (frontEquiv keep))).base)) := by
  obtain ⟨f',Q',hf',hv,hprob⟩ := window_listed hbm hb0 hb hL hW Z.V (Slice.raise Z.fits hBb)
    Z.item.F hF D Wn hc hp
  have hL₂0 : 0 ≤ L₂ := by linarith only [hL₂,hCc]
  have h1 : (f':ℝ)*L₂ ≤ (bm^35)^320*L₂ := mul_le_mul_of_nonneg_right hf' hL₂0
  have h2 : (f':ℝ)*((I.n:ℝ)*(7*L₂)) ≤ (bm^35)^320*((I.n:ℝ)*(7*L₂)) :=
    mul_le_mul_of_nonneg_right hf' (mul_nonneg (Nat.cast_nonneg _) (by linarith only [hL₂0]))
  have he' : L₂+(2*f'*L₂+22*L₂) ≤ Bd := by linarith only [he,h1]
  have hr₂' : 4*f'*L₂+f'*(I.n*(7*L₂)) ≤ Bd := by linarith only [hr₂,h1,h2]
  have hJ : ∀ j, ((Groups.head (restrict Z.V (frontEquiv keep))).len j : ℝ) ≤
      A.sides (frontEquiv keep (Fin.castAdd (frozenCount keep) j)) :=
    fun j => Nat.cast_le.mpr (Z.fits.len (frontEquiv keep (Fin.castAdd (frozenCount keep) j)))
  have hsub : (c - 2 * exp (-(bm^2/2))) * exp (-(listCost (bm^35))) / 2 *
      exp (-(price Z.item.d f' Z.item.k L)) / 2 ≤
      (H.law call).prob (fun R => ∃ g, SubMatched A L keep a Z.V D
        (Groups.head (restrict Z.V (frontEquiv keep))).len
        (Groups.head (restrict Z.V (frontEquiv keep))).nonempty Q' R g) :=
    hprob.le.trans (Rule.prob_mono fun R _ hR => by
      obtain ⟨g,_,hm⟩ := hR
      exact ⟨g,hm⟩)
  obtain ⟨gs,K₀,h0,hK,hT⟩ := sub_top H call
    (Groups.head (restrict Z.V (frontEquiv keep))).nonempty Q' hv (hr f' hf') j₀ hCc hN hn hj
    hu hB hNb hsize (hcard f' hf') hstep hL₂ hJ hNl hν hc₀ hnL (hf'.trans hfL) he' hr₂' hBd
    hedge hH₁ hCH hBt hsub
  exact ⟨f',Q',gs,K₀,hf',h0,hK,hprob,fun R g hm => hT R g hm _⟩

end chart

end DX
end FourTerm
