module

public import FourTermBound.DVXCommonDivision
public import FourTermBound.DVXSubBox
public import FourTermBound.DVXLongFits

@[expose] public section

/-!
# The row data of DH section 3 at every matched sample of a window

Written by Claude (step C4 for `SampleContacts`; DS section 2, "DH section 3
verbatim", first part). `sub_common` gives one valid cluster with a common
structure at every sample that is matched with a fixed pair system on a box
of the kept variables. If such samples have a share of the actual sampling
law, `common_division` gives one division of the cluster that is cheap on
the path of every sample, and `Common.rows_long` then gives the row data of
DH section 3 at every matched sample, for every value of the frozen
variables, with the same cluster and the same division.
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

section chart
variable {A : Chart p w U}

/-- One cluster and one division give the row data at every sample that is
matched with the pair system `Q'` on the box with sides `Hs` of the kept
variables, as soon as such samples have weight at least `c₁` under the
actual sampling law. -/
theorem sub_rows (H : LiftLaw A) (call : Call p C δ w t I f U)
    {L Bc Cc : ℝ} {keep : Fin A.total → Prop} {a : Pt I.n → ℝ}
    {V : Progressions A.total} {d' k' f' : ℕ} {F : Test d' k'} {b : ℝ}
    {D : DJ.Expansion F (b^2)} {Hs : Fin (keptCount keep) → ℕ} (hs : ∀ i, 0 < Hs i)
    (Q' : DH.Pairs I.n d' k' f') (hv : Q'.Valid F.G L)
    (hr : DH.Pairs.Room (⟨keptCount keep,Hs,hs⟩ : Box) d' k' f' L Bc Cc)
    (j₀ : Fin (keptCount keep)) {N : ℕ} {L₂ Bd H₁ bb c₁ c₂ lam ν : ℝ}
    (hL : 10 ≤ Cc) (hN : 0 < N) (hn : 20*(Cc+1) ≤ log N)
    (hj : (N:ℝ) ≤ 4*DH.edge (⟨keptCount keep,Hs,hs⟩ : Box) j₀)
    (hu : ∀ l : Fin I.n, N ≤
      ⌊A.half false (some (frontEquiv keep (Fin.castAdd (frozenCount keep) j₀))) /
        A.pitch l (some (frontEquiv keep (Fin.castAdd (frozenCount keep) j₀)))⌋₊)
    (hB : 100 ≤ bb) (hNb : log N ≤ bb)
    (hsize : exp (-(3*(Cc+1))) + 2*exp (-bb) + exp (14*bb*bb) * exp (-(P p^7)) < c₂)
    (hcard : exp Cc * c₂ < c₁)
    (hstep : ((Groups.head (restrict V (frontEquiv keep))).step:ℝ) ≤ exp (Cc+1))
    (hL₂ : 8*(Cc+1) ≤ 7*L₂)
    (hJ : ∀ j, (Hs j : ℝ) ≤
      A.sides (frontEquiv keep (Fin.castAdd (frozenCount keep) j)))
    (hNl : exp (-lam) *
      (A.sides (frontEquiv keep (Fin.castAdd (frozenCount keep) j₀)) : ℝ) ≤ N)
    (hν : exp (-ν) ≤
      A.half false (some (frontEquiv keep (Fin.castAdd (frozenCount keep) j₀))))
    (hc₀ : 2 * (keptCount keep:ℝ) * exp (lam + ν) ≤ exp L₂)
    (hnL : (I.n:ℝ) ≤ L₂) (hfL : (f':ℝ) ≤ L₂)
    (he : L₂+(2*f'*L₂+22*L₂) ≤ Bd) (hr₂ : 4*f'*L₂+f'*(I.n*(7*L₂)) ≤ Bd)
    (hBd : Cc ≤ Bd)
    (hedge : ∀ i, exp (6*Bd) < DH.edge (⟨keptCount keep,Hs,hs⟩ : Box) i)
    (hH₁ : 16*Bd ≤ H₁)
    (hc : c₁ ≤ (H.law call).prob
      (fun R => ∃ g, SubMatched A L keep a V D Hs hs Q' R g)) :
    ∃ (Tc : DH.Cluster I.n d' k' f') (D₀ : DH.Cluster.Division Tc.M Tc.X),
      Tc.Valid F.G Cc ∧
      ∀ (R : Drawn A) (g : Orbit A.total d' k'), SubMatched A L keep a V D Hs hs Q' R g →
        ∀ w₀ : Pt (frozenCount keep),
          Nonempty (RowData F (Signal.hidden D V.support (a ∘ R.R.site) g.X g.Z)
            (⟨keptCount keep,Hs,hs⟩ : Box) H₁ (DH.Cluster.Common.v₀ D₀) Tc.S
            (Tc.center D₀) Tc.K
            (keepPath ((siteOf R.R).perm (frontEquiv keep))
              (Groups.head (restrict V (frontEquiv keep))) w₀)
            (keepOrbit (permOrbit g (frontEquiv keep))
              (Groups.head (restrict V (frontEquiv keep))) w₀)) := by
  obtain ⟨Tc,hC,hcom⟩ := sub_common (a := a) (V := V) (D := D) hs Q' hv hr
  obtain ⟨D₀,hD⟩ := common_division H call hC (frontEquiv keep)
    (Groups.head (restrict V (frontEquiv keep))) Hs hs j₀ hL hN hn hj hu hB hNb hsize
    hcard hstep hL₂ hJ hNl hν hc₀ hnL hfL he hr₂
    (hc.trans (Rule.prob_mono (fun R _ ⟨g,hg⟩ => ⟨_,_,0,hcom R g hg 0⟩)))
  refine ⟨Tc,D₀,hC,fun R g hg w₀ => ?_⟩
  obtain ⟨Vc⟩ := hcom R g hg w₀
  exact Vc.rows_long hC D₀ hBd (hD R.R w₀) hedge hH₁

end chart

end DX
end FourTerm
