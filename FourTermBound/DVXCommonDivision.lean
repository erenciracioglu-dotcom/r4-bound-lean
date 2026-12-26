module

public import FourTermBound.DVXKeepRange
public import FourTermBound.DVXTableRange
public import FourTermBound.DVXLongClose

@[expose] public section

/-!
# One division that is cheap on the path of every sample

Written by Claude (step C4 for `SampleContacts`; the replacement for DH (5)
in section 2 of the DS note, assembled). If a valid cluster has a common
structure, on the box of the kept variables, at a share of the samples of
the actual sampling law of a chart (for some hidden space, some orbit and
some value of the frozen variables), then there is one division of the
cluster that is cheap on the path of EVERY sample and every value of the
frozen variables. The steps: `Common.close_long` (one column is close with a
small denominator), a pigeonhole over the denominator, `law_approximates`
(the tilt transfer, the fibre argument and the gap lemma),
`Approximates.obtain_table`, and `Table.cheap_range` with `keep_range`.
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

variable {m m' : ℕ}
variable {p d C : ℕ} {w t c δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}
variable {A : Chart p w U}

lemma denominators_card (L : ℝ) : ((DH.denominators L).card : ℝ) ≤ exp L := by
  unfold DH.denominators
  rw [Nat.card_Icc,Nat.add_sub_cancel]
  exact Nat.floor_le (exp_pos L).le

/-- From a common structure of a valid cluster at a share of the samples to
one division of the cluster that is cheap on the path of every sample. -/
theorem common_division (H : LiftLaw A) (call : Call p C δ w t I f U)
    {d' k' f' : ℕ} {G : Law d' k'} {Tc : DH.Cluster I.n d' k' f'} {Cc : ℝ}
    (hC : Tc.Valid G Cc) (σ : Fin (m + m') ≃ Fin A.total) (W : Progressions m)
    (Hs : Fin m → ℕ) (hs : ∀ j, 0 < Hs j) (j₀ : Fin m)
    {N : ℕ} {L₂ Bd bb c₁ c₂ lam ν : ℝ}
    (hL : 10 ≤ Cc) (hN : 0 < N) (hn : 20*(Cc+1) ≤ log N)
    (hj : (N:ℝ) ≤ 4*DH.edge (⟨m,Hs,hs⟩ : Box) j₀)
    (hu : ∀ l : Fin I.n, N ≤ ⌊A.half false (some (σ (Fin.castAdd m' j₀))) /
      A.pitch l (some (σ (Fin.castAdd m' j₀)))⌋₊)
    (hB : 100 ≤ bb) (hNb : log N ≤ bb)
    (hsize : exp (-(3*(Cc+1))) + 2*exp (-bb) + exp (14*bb*bb) * exp (-(P p^7)) < c₂)
    (hcard : exp Cc * c₂ < c₁)
    (hstep : (W.step:ℝ) ≤ exp (Cc+1)) (hL₂ : 8*(Cc+1) ≤ 7*L₂)
    (hJ : ∀ j, (Hs j : ℝ) ≤ A.sides (σ (Fin.castAdd m' j)))
    (hNl : exp (-lam) * (A.sides (σ (Fin.castAdd m' j₀)) : ℝ) ≤ N)
    (hν : exp (-ν) ≤ A.half false (some (σ (Fin.castAdd m' j₀))))
    (hc₀ : 2 * (m:ℝ) * exp (lam + ν) ≤ exp L₂)
    (hnL : (I.n:ℝ) ≤ L₂) (hfL : (f':ℝ) ≤ L₂)
    (he : L₂+(2*f'*L₂+22*L₂) ≤ Bd) (hr : 4*f'*L₂+f'*(I.n*(7*L₂)) ≤ Bd)
    (hc : c₁ ≤ (H.law call).prob (fun R =>
      ∃ (H₀ : AddSubgroup (Vec k')) (g₀ : Orbit m d' k') (w₀ : Pt m'),
        Nonempty (Tc.Common G H₀ (⟨m,Hs,hs⟩ : Box) Cc
          (keepPath ((siteOf R.R).perm σ) W w₀) g₀))) :
    ∃ D₀ : DH.Cluster.Division Tc.M Tc.X, ∀ (R : Spatial A) (w₀ : Pt m'),
      DH.Cluster.Cheap D₀ (⟨m,Hs,hs⟩ : Box) Bd (keepPath ((siteOf R).perm σ) W w₀) := by
  have hc2 : 0 ≤ c₂ := by
    have h1 := exp_pos (-(3*(Cc+1)))
    have h2 := exp_pos (-bb)
    have h3 := mul_pos (exp_pos (14*bb*bb)) (exp_pos (-(P p^7)))
    linarith only [hsize,h1,h2,h3]
  obtain ⟨p₀,hp₀,hprob⟩ := Rule.pigeonhole (Q := H.law call) (s := DH.denominators Cc)
    (P := fun R => ∃ (H₀ : AddSubgroup (Vec k')) (g₀ : Orbit m d' k') (w₀ : Pt m'),
      Nonempty (Tc.Common G H₀ (⟨m,Hs,hs⟩ : Box) Cc
        (keepPath ((siteOf R.R).perm σ) W w₀) g₀))
    (fun (q : ℕ) (R : Drawn A) => ∃ w₀ : Pt m',
      DH.closeColumn Tc.M Tc.X q N Cc j₀ (keepPath ((siteOf R.R).perm σ) W w₀))
    (by
      rintro R _ ⟨H₀,g₀,w₀,⟨V⟩⟩
      obtain ⟨q,hq,hcl⟩ := V.close_long hC hN hL j₀ hj
      exact ⟨q,hq,w₀,hcl⟩)
    (u := c₂)
    (lt_of_lt_of_le (lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (denominators_card Cc) hc2) hcard) hc)
  have hp1 := mem_Icc.mp hp₀
  have hpb : (p₀:ℝ) ≤ exp Cc :=
    (Nat.cast_le.mpr hp1.2).trans (Nat.floor_le (exp_pos _).le)
  have ha := law_approximates H call σ W j₀ hL hN hn hu hp1.1 hpb hB hNb hsize hstep hL₂
    hprob.le
  obtain ⟨Z⟩ := ha.obtain_table (by linarith only [hL,hL₂])
  refine ⟨Z.division,fun R w₀ => ?_⟩
  exact Z.cheap_range (by positivity) hc₀
    (fun y hy l => keep_range call R σ W w₀ Hs hs j₀ hJ hNl hν y hy l)
    hnL hfL (fun i j => (hC.plane i j).trans (exp_monotone (by linarith only [hL,hL₂])))
    he hr

end DX
end FourTerm
