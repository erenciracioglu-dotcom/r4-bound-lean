module

public import FourTermBound.DVXWindowRowData
public import FourTermBound.DVRowsToTop
public import FourTermBound.DVPartnerAssemble

@[expose] public section

/-!
# The fixed orbit of a window: DH (6) on the kept variables

Written by Claude (step C4 for `SampleContacts`; the end of section 2 of the
DS note: "We have DH (6) in v ... the fixed orbit g_* does not use z or any
path-specific coefficients. Only its degree-two homogeneous match and
horizontal match have been imposed"). From `sub_rows` (one cluster and one
division with the row data at every matched sample), Astra's
`Cluster.fixed` and `RowData.solve` give one orbit `gs` on the sites and one
map `K₀`, the same for all samples and all values of the frozen variables,
with Astra's structure `Top` (the principal part of the orbit of the sample
along the kept variables is, modulo the hidden space of the window, the
product of a bounded left factor, the fast part of `gs` along the path and a
rational right factor) at every matched sample.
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

/-- One fixed orbit `gs` on the sites and one map `K₀` with the structure
`Top` at every sample that is matched with the pair system `Q'` on the box
with sides `Hs` of the kept variables, for every value of the frozen
variables. -/
theorem sub_top (H : LiftLaw A) (call : Call p C δ w t I f U)
    {L Bc Cc : ℝ} {keep : Fin A.total → Prop} {a : Pt I.n → ℝ}
    {V : Progressions A.total} {d' k' f' : ℕ} {F : Test d' k'} {b : ℝ}
    {D : DJ.Expansion F (b^2)} {Hs : Fin (keptCount keep) → ℕ} (hs : ∀ i, 0 < Hs i)
    (Q' : DH.Pairs I.n d' k' f') (hv : Q'.Valid F.G L)
    (hr : DH.Pairs.Room (⟨keptCount keep,Hs,hs⟩ : Box) d' k' f' L Bc Cc)
    (j₀ : Fin (keptCount keep)) {N : ℕ} {L₂ Bd H₁ Bt bb c₁ c₂ lam ν : ℝ}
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
    (hH₁ : 16*Bd ≤ H₁) (hCH : Cc ≤ H₁) (hBt : (4*(k':ℝ)+2)*H₁ ≤ Bt)
    (hc : c₁ ≤ (H.law call).prob
      (fun R => ∃ g, SubMatched A L keep a V D Hs hs Q' R g)) :
    ∃ (gs : Orbit I.n d' k') (K₀ : Vec d' →ₗ[ℝ] Vec d'), gs.X 0 = 0 ∧ Param K₀ H₁ ∧
      ∀ (R : Drawn A) (g : Orbit A.total d' k'), SubMatched A L keep a V D Hs hs Q' R g →
        ∀ w₀ : Pt (frozenCount keep), ∃ q : ℕ,
          Nonempty (Top F (Signal.hidden D V.support (a ∘ R.R.site) g.X g.Z)
            (⟨keptCount keep,Hs,hs⟩ : Box) Bt gs K₀ q
            (keepPath ((siteOf R.R).perm (frontEquiv keep))
              (Groups.head (restrict V (frontEquiv keep))) w₀)
            (keepOrbit (permOrbit g (frontEquiv keep))
              (Groups.head (restrict V (frontEquiv keep))) w₀)) := by
  obtain ⟨Tc,D₀,hC,hrows⟩ := sub_rows H call hs Q' hv hr j₀ hL hN hn hj hu hB hNb hsize
    hcard hstep hL₂ hJ hNl hν hc₀ hnL hfL he hr₂ hBd hedge hH₁ hc
  have C₀ := Cluster.fixed hC D₀ hCH
  refine ⟨ambient (DH.Cluster.Common.v₀ D₀) Tc.S C₀.ambientZ,Tc.K,
    map_zero (DH.Cluster.Common.v₀ D₀),C₀.param,fun R g hg w₀ => ?_⟩
  obtain ⟨Tr⟩ := hrows R g hg w₀
  exact Tr.solve C₀ hBt

end chart

end DX
end FourTerm
