module

public import FourTermBound.DVXWindowList
public import FourTermBound.DVDHPairInput

@[expose] public section

/-!
# From a matched pair system to a common cluster

Written by Claude (step C4 for `SampleContacts`; the first link of DH
section 3 on the long variables). Astra's `paired.available` and
`sufficient` are repeated for a pair system that is matched with the hidden
space of the whole window (`WinMatched`): under the numeric conditions
`Pairs.Room` for the box of the long variables, a valid fixed pair system
gives one valid cluster, and at every sample and orbit at which the pair
system is matched the cluster is common, for every value of the frozen
variables.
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

variable {p d C : ℕ} {w t : ℝ} {I : Box} {U : Fiber I d}

section chart
variable {A : Chart p w U}

theorem win_common {L Bc Cc : ℝ} {keep : Fin A.total → Prop} {a : Pt I.n → ℝ} {V : Progressions A.total}
    {d' k' f' : ℕ} {F : Test d' k'} {b : ℝ} {D : DJ.Expansion F (b^2)}
    (Q' : DH.Pairs I.n d' k' f') (hv : Q'.Valid F.G L)
    (hr : DH.Pairs.Room (Groups.head (restrict V (frontEquiv keep))).box
      d' k' f' L Bc Cc) :
    ∃ Tc : DH.Cluster I.n d' k' f', Tc.Valid F.G Cc ∧
      ∀ (R : Drawn A) (g : Orbit A.total d' k'), WinMatched A L keep a V D Q' R g →
        ∀ w₀ : Pt (frozenCount keep),
          Nonempty (Tc.Common F.G (Signal.hidden D V.support (a ∘ R.R.site) g.X g.Z)
            (Groups.head (restrict V (frontEquiv keep))).box Cc
            (keepPath ((siteOf R.R).perm (frontEquiv keep))
              (Groups.head (restrict V (frontEquiv keep))) w₀)
            (keepOrbit (permOrbit g (frontEquiv keep))
              (Groups.head (restrict V (frontEquiv keep))) w₀)) := by
  obtain ⟨A₀⟩ := Resolution.build hr.one hr.target hr.partner hv.height hr.sectionCost
  have hg := hv.geometry A₀ hr.one hr.count hr.partner hr.small
  refine ⟨Q'.cluster A₀,hg.raise hr.final,fun R g hm w₀ => ?_⟩
  obtain ⟨Z,hz⟩ := (hm w₀).solve hv (by linarith only [hr.one]) hr.double hr.stacked
  exact (hm w₀).link A₀ hv hg hr.small hr.size hr.edges hz hr.slow hr.rat

end chart

end DX
end FourTerm
