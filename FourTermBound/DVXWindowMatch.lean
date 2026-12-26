module

public import FourTermBound.DVXWindowSizes
public import FourTermBound.DVCombinePartners
public import FourTermBound.DVScalarMenuBounds
public import FourTermBound.DVFrameCatalogue

@[expose] public section

/-!
# One sample: matched partners on the box of the long variables

Written by Claude (step C4 for `SampleContacts`; DS section 2, the step from
the factors of the single rows to one system of partners). For a sample at
which `WindowRows` holds and for a window (a slice `V`, a test `F`, an
expansion `D` of `F` and an orbit `g`): a frame for the rows that are active
on the whole window, a partner from Astra's menu for each row of the frame,
and Astra's `Bundle.combine` give one option `Qp` from the list
`Offers.options` and rows `R₁` such that the pair system is valid and is
matched, on the box of the long variables, with the hidden space of the whole
window. The same `R₁` serves every value `w₀` of the frozen variables, since
`Pairs.Matched` reads only the slopes of the path and the principal part of
the orbit.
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
open DH.Offers DH.Catalogue

section frozen
variable {n m m' d' k' f' : ℕ}

/-- The principal part of an orbit along the kept variables does not depend
on the value of the frozen variables. -/
lemma principal_frozen (g : Orbit (m + m') d' k') (W : Progressions m) (w' w₀ : Pt m')
    (y : Pt m) :
    DH.principal (keepOrbit g W w') y = DH.principal (keepOrbit g W w₀) y := by
  have h := keepOrbit_principal g W W w' w₀ 1 (Nat.mul_one _).symm y
  rw [Nat.cast_one,one_smul] at h
  exact h

lemma direction_frozen (g : Orbit (m + m') d' k') (W : Progressions m) (w' w₀ : Pt m') :
    DH.direction (keepOrbit g W w') = DH.direction (keepOrbit g W w₀) :=
  AddMonoidHom.ext fun y => congrArg Prod.fst (principal_frozen g W w' w₀ y)

/-- A matched pair system on the box of the kept variables is matched for
every value of the frozen variables. -/
lemma matched_frozen {G : Law d' k'} {H₀ : AddSubgroup (Vec k')} {L : ℝ}
    (Q : DH.Pairs n d' k' f') (Φ : AffSite n (m + m')) (g : Orbit (m + m') d' k')
    (W : Progressions m) (w' w₀ : Pt m')
    (h : Q.Matched G H₀ W.box L (keepPath Φ W w') (keepOrbit g W w')) :
    Q.Matched G H₀ W.box L (keepPath Φ W w₀) (keepOrbit g W w₀) := by
  have hd := direction_frozen g W w₀ w'
  have hp : (fun y => (DH.principal (keepOrbit g W w₀) y).2) =
      (fun y => (DH.principal (keepOrbit g W w') y).2) :=
    funext fun y => congrArg Prod.snd (principal_frozen g W w₀ w' y)
  refine ⟨h.1,fun i hi => ?_⟩
  obtain ⟨V,hf,he⟩ := h.2 i hi
  refine ⟨V,?_,?_⟩
  · show V.Fits (Q.R i) (DH.direction (keepOrbit g W w₀)) (Q.onSlope (keepPath Φ W w'))
    rw [hd]
    exact hf
  · show V.Equation Q.S G Q.W i (DH.direction (keepOrbit g W w₀))
      (Q.onSlope (keepPath Φ W w'))
      (fun y => (DH.principal (keepOrbit g W w₀) y).2)
      (Q.Z ∘ DI.Sample.motion (keepPath Φ W w').1) L
    rw [hd,hp]
    exact he

end frozen

variable {p d C : ℕ} {w t : ℝ} {I : Box} {U : Fiber I d}

/-- The series whose terms are the partner terms of a list, with zero
coefficients; only its terms are used. -/
def listSeries {n₀ : ℕ} (H : Fin n₀ → DG.Term I.n) : DG.QuadSeries I.n :=
  ⟨univ.image H,fun _ => 0⟩

lemma list_small {n₀ : ℕ} {H : Fin n₀ → DG.Term I.n} {bm : ℝ} (hx : 100 ≤ bm)
    (hcount : (n₀:ℝ) ≤ exp (bm^10000))
    (hdat : ∀ i, Data (H i).F (4*(bm^49)^185)) :
    (listSeries H).Small ((bm^35)^289) := by
  have e : (bm^35)^289 = bm^10115 := by rw [← pow_mul]
  have hx1 : (1:ℝ) ≤ bm := by linarith only [hx]
  refine ⟨?_,?_,?_⟩
  · have hc : ((univ.image H).card:ℝ) ≤ (n₀:ℝ) := by
      have h1 := Finset.card_image_le (s := (univ : Finset (Fin n₀))) (f := H)
      rw [Finset.card_univ,Fintype.card_fin] at h1
      exact_mod_cast h1
    rw [e]
    exact (hc.trans hcount).trans (exp_le_exp.mpr (pow_le_pow_right₀ hx1 (by norm_num)))
  · have hz : ∑ H' ∈ (listSeries H).terms, ‖(listSeries H).coeff H'‖ = 0 :=
      Finset.sum_eq_zero fun _ _ => norm_zero
    rw [hz]
    exact (exp_pos _).le
  · intro H' hH'
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hH'
    exact (hdat i).increase (data_room hx)

section chart
variable {A : Chart p w U}

/-- DS section 2 for one sample and one window: an option from the list and
rows `R₁` with a valid pair system that is matched, on the box of the long
variables and for every value of the frozen ones, with the hidden space of
the whole window. -/
theorem window_matched {b bm L : ℝ} {keep : Fin A.total → Prop} {a : Pt I.n → ℝ} {n₀ : ℕ}
    {H : Fin n₀ → DG.Term I.n} {R : Drawn A}
    (hx : 100 ≤ bm) (hb0 : 0 ≤ b) (hb : b ≤ bm) (hL : 2 * bm^52500 ≤ L)
    (hcount : (n₀:ℝ) ≤ exp (bm^10000))
    (hdat : ∀ i, Data (H i).F (4*(bm^49)^185))
    (h : WindowRows A bm (Signal.cutoff b) L keep a H R)
    (V : Progressions A.total) (hV : DI.Slice bm A.box V)
    {d' k' : ℕ} (F : Test d' k') (hF : Data F bm) (D : DJ.Expansion F (b^2))
    (g : Orbit A.total d' k') :
    ∃ Qp ∈ options d' k' (menu (listSeries H) (bm^35)) (bm^35),
      ∃ R₁, (Qp.2.replaceRows R₁).Valid F.G L ∧
        ∀ w₀ : Pt (frozenCount keep),
          (Qp.2.replaceRows R₁).Matched F.G
            (Signal.hidden D V.support (a ∘ R.R.site) g.X g.Z)
            (Groups.head (restrict V (frontEquiv keep))).box L
            (keepPath ((siteOf R.R).perm (frontEquiv keep))
              (Groups.head (restrict V (frontEquiv keep))) w₀)
            (keepOrbit (permOrbit g (frontEquiv keep))
              (Groups.head (restrict V (frontEquiv keep))) w₀) := by
  have hx1 : (1:ℝ) ≤ bm := by linarith only [hx]
  have hx0 : (0:ℝ) ≤ bm := by linarith only [hx]
  have hb35 : bm ≤ bm^35 := le_self_pow₀ hx1 (by norm_num)
  have h35 : (100:ℝ) ≤ bm^35 := hx.trans hb35
  have e52 : (bm^35)^1500 = bm^52500 := by rw [← pow_mul]
  have hrow : Pairs.rowLevel (bm^35) = (bm^35)^1500 := rfl
  have a0 : 0 ≤ bm^52500 := pow_nonneg hx0 _
  have hrl : Pairs.rowLevel (bm^35) ≤ L := by
    rw [hrow,e52]
    linarith only [a0,hL]
  have hβ : b^2 ≤ bm^6 :=
    (pow_le_pow_left₀ hb0 hb 2).trans (pow_le_pow_right₀ hx1 (by norm_num))
  obtain ⟨S,_,hgood,hk,hact⟩ := active_frame D (a ∘ R.R.site) g V.support
  have hh (j : Fin k') : ∃ pa ∈ menu (listSeries H) (bm^35), j ∉ S.free →
      ∀ w₀ : Pt (frozenCount keep),
        Nonempty (pa.Factor (S.M j) F.G
          (Groups.head (restrict V (frontEquiv keep))).box L
          (keepPath ((siteOf R.R).perm (frontEquiv keep))
            (Groups.head (restrict V (frontEquiv keep))) w₀)
          (keepOrbit (permOrbit g (frontEquiv keep))
            (Groups.head (restrict V (frontEquiv keep))) w₀)) := by
    by_cases hj : j ∈ S.free
    · exact ⟨emptyPartner I.n,Finset.mem_insert_self _ _,fun h' => (h' hj).elim⟩
    · obtain ⟨i,v,hv,hfac⟩ :=
        h V hV d' k' F (b^2) D g (S.M j) hF (sq_nonneg b) hβ (hact j hj)
      exact ⟨_,in_menu (Finset.mem_image_of_mem H (Finset.mem_univ i)) hv,fun _ => hfac⟩
  choose pa hpa hfac using hh
  have hsmall := menu_small h35 (list_small hx hcount hdat)
  have hb10 : b^10 ≤ bm^10 := pow_le_pow_left₀ hb0 hb 10
  have hb10' : bm^10 ≤ (bm^35)^10 := pow_le_pow_left₀ hx0 hb35 10
  have a1 := pstep hx (show 10 < 52500 by norm_num)
  have a2 := pstep hx (show 1 < 52500 by norm_num)
  rw [pow_one] at a2
  have hS35 : S ∈ frames k' ((bm^35)^10) :=
    listed fun i j => (hgood i j).trans (exp_le_exp.mpr (hb10.trans hb10'))
  obtain ⟨R₁,hv,hm⟩ := Bundle.combine (d := d') (S₀ := S) (G := F.G) (L := L)
    (H₀ := Signal.hidden D V.support (a ∘ R.R.site) g.X g.Z)
    (J := (Groups.head (restrict V (frontEquiv keep))).box)
    (P := keepPath ((siteOf R.R).perm (frontEquiv keep))
      (Groups.head (restrict V (frontEquiv keep))) 0)
    (g₀ := keepOrbit (permOrbit g (frontEquiv keep))
      (Groups.head (restrict V (frontEquiv keep))) 0)
    (a := pa)
    (fun i j => (hgood i j).trans (exp_le_exp.mpr (by linarith only [hb10,a1,a0,hL,hx])))
    (law_height hF (by linarith only [a2,a0,hL]))
    (fun i => (hsmall.law (pa i) (hpa i)).raise hrl)
    hk (fun j hj => hfac j hj 0)
  refine ⟨⟨Bundle.total pa,Bundle.group pa S⟩,
    Finset.mem_image.mpr ⟨(S,pa),Finset.mem_product.mpr ⟨hS35,tuples_mem.mpr hpa⟩,rfl⟩,
    R₁,hv,fun w₀ => matched_frozen _ _ _ _ 0 w₀ hm⟩

end chart

end DX
end FourTerm
