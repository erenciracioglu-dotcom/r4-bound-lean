module

public import FourTermBound.DVXWindowCommon

@[expose] public section

/-!
# Passing to a smaller box

Written by Claude (step C4 for `SampleContacts`). Astra's DH section 3 is
written for a sampling box with `Sides J N`: 32 variables whose sides are
pairwise coprime and lie between `N/2` and `N`. The box of the kept variables
of a window has other sides. A matched pair system reads the box only through
the bounds `Slow J L` on the sites of the box, so it stays matched on every
smaller box with the same variables, the same path and the same orbit. The
statements `WinMatched` and `win_common` are repeated for such a box.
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

section boxes
variable {n m d' k' f' : ℕ} {H' H : Fin m → ℕ}

/-- The sites of a smaller box are sites of the larger box. -/
lemma sites_sub (h' : ∀ i, 0 < H' i) (h : ∀ i, 0 < H i) (hle : ∀ i, H' i ≤ H i)
    {y : Pt m} (hy : y ∈ (⟨m,H',h'⟩ : Box).sites) : y ∈ (⟨m,H,h⟩ : Box).sites := by
  rw [Box.mem (⟨m,H,h⟩ : Box) y]
  have hy' := (Box.mem (⟨m,H',h'⟩ : Box) y).mp hy
  exact fun i => ⟨(hy' i).1,(hy' i).2.trans_le (by exact_mod_cast hle i)⟩

lemma slow_sub (h' : ∀ i, 0 < H' i) (h : ∀ i, 0 < H i) (hle : ∀ i, H' i ≤ H i)
    {L : ℝ} {u : Pt m → Vec d'} (hs : DH.Slow (⟨m,H,h⟩ : Box) L u) :
    DH.Slow (⟨m,H',h'⟩ : Box) L u :=
  fun y hy => hs y (sites_sub h' h hle hy)

/-- A division pair on a box is a division pair on a smaller box. -/
def subPair (h' : ∀ i, 0 < H' i) (h : ∀ i, 0 < H i) (hle : ∀ i, H' i ≤ H i) {L : ℝ}
    (V : DivisionPair (⟨m,H,h⟩ : Box) d' f' L) :
    DivisionPair (⟨m,H',h'⟩ : Box) d' f' L :=
  ⟨V.e,V.r,V.E,V.D,slow_sub h' h hle V.es,V.rr,slow_sub h' h hle V.Es,V.Dr⟩

/-- A pair system matched on a box is matched on every smaller box. -/
lemma matched_sub {G : Law d' k'} {H₀ : AddSubgroup (Vec k')} {L : ℝ}
    (h' : ∀ i, 0 < H' i) (h : ∀ i, 0 < H i) (hle : ∀ i, H' i ≤ H i)
    (Q : DH.Pairs n d' k' f') (P₀ : DI.Sample.Path n m) (g₀ : Orbit m d' k')
    (hm : Q.Matched G H₀ (⟨m,H,h⟩ : Box) L P₀ g₀) :
    Q.Matched G H₀ (⟨m,H',h'⟩ : Box) L P₀ g₀ := by
  refine ⟨hm.1,fun i hi => ?_⟩
  obtain ⟨V,hf,z,t,hz,ht,hpz,hpt,hres⟩ := hm.2 i hi
  exact ⟨subPair h' h hle V,hf,z,t,slow_sub h' h hle hz,ht,hpz,hpt,hres⟩

end boxes

variable {p d C : ℕ} {w t : ℝ} {I : Box} {U : Fiber I d}

section chart
variable {A : Chart p w U}

/-- As `WinMatched`, on a box with the kept variables and sides `Hs`. -/
def SubMatched (A : Chart p w U) (L : ℝ) (keep : Fin A.total → Prop) (a : Pt I.n → ℝ)
    (V : Progressions A.total) {d' k' f' : ℕ} {F : Test d' k'} {b : ℝ}
    (D : DJ.Expansion F (b^2)) (Hs : Fin (keptCount keep) → ℕ) (hs : ∀ i, 0 < Hs i)
    (Q : DH.Pairs I.n d' k' f') (R : Drawn A) (g : Orbit A.total d' k') : Prop :=
  ∀ w₀ : Pt (frozenCount keep),
    Q.Matched F.G (Signal.hidden D V.support (a ∘ R.R.site) g.X g.Z)
      (⟨keptCount keep,Hs,hs⟩ : Box) L
      (keepPath ((siteOf R.R).perm (frontEquiv keep))
        (Groups.head (restrict V (frontEquiv keep))) w₀)
      (keepOrbit (permOrbit g (frontEquiv keep))
        (Groups.head (restrict V (frontEquiv keep))) w₀)

/-- A pair system matched on the box of the kept variables of a window is
matched on every smaller box. -/
lemma win_sub {L : ℝ} {keep : Fin A.total → Prop} {a : Pt I.n → ℝ}
    {V : Progressions A.total} {d' k' f' : ℕ} {F : Test d' k'} {b : ℝ}
    {D : DJ.Expansion F (b^2)} {Hs : Fin (keptCount keep) → ℕ} (hs : ∀ i, 0 < Hs i)
    (hle : ∀ i, Hs i ≤ (Groups.head (restrict V (frontEquiv keep))).len i)
    {Q : DH.Pairs I.n d' k' f'} {R : Drawn A} {g : Orbit A.total d' k'}
    (hm : WinMatched A L keep a V D Q R g) : SubMatched A L keep a V D Hs hs Q R g :=
  fun w₀ => matched_sub hs (Groups.head (restrict V (frontEquiv keep))).nonempty hle
    Q _ _ (hm w₀)

/-- As `win_common`, on a smaller box. -/
theorem sub_common {L Bc Cc : ℝ} {keep : Fin A.total → Prop} {a : Pt I.n → ℝ}
    {V : Progressions A.total} {d' k' f' : ℕ} {F : Test d' k'} {b : ℝ}
    {D : DJ.Expansion F (b^2)} {Hs : Fin (keptCount keep) → ℕ} (hs : ∀ i, 0 < Hs i)
    (Q' : DH.Pairs I.n d' k' f') (hv : Q'.Valid F.G L)
    (hr : DH.Pairs.Room (⟨keptCount keep,Hs,hs⟩ : Box) d' k' f' L Bc Cc) :
    ∃ Tc : DH.Cluster I.n d' k' f', Tc.Valid F.G Cc ∧
      ∀ (R : Drawn A) (g : Orbit A.total d' k'), SubMatched A L keep a V D Hs hs Q' R g →
        ∀ w₀ : Pt (frozenCount keep),
          Nonempty (Tc.Common F.G (Signal.hidden D V.support (a ∘ R.R.site) g.X g.Z)
            (⟨keptCount keep,Hs,hs⟩ : Box) Cc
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
