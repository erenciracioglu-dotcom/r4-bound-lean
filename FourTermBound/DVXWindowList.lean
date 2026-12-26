module

public import FourTermBound.DVXWindowMatch
public import FourTermBound.DVFreezeSpaces
public import FourTermBound.DVDHScalarInput

@[expose] public section

/-!
# One pair system for many samples

Written by Claude (step C4 for `SampleContacts`; DS section 2, "pigeonhole").
`window_matched` gives, at each good sample, an option from a list and rows
with a valid pair system matched with the hidden space of the whole window.
Here the two pigeonholes of Astra's `Listed.fix_partners` and
`freeze_spaces` are repeated for a rule on the samples of a chart and for an
arbitrary property `Wn` of a sample and an orbit: first over the list of
options, then over the book of codes. The result is one fixed valid pair
system `Q'` that is matched at a share of the samples.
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

/-- The loss of one pigeonhole over a list of at most `exp κ` entries. -/
lemma pigeon_room {card κ x : ℝ} (hcard : card ≤ exp κ) (hx : 0 < x) :
    card * (x * exp (-κ) / 2) < x := by
  have hn : 0 ≤ x * exp (-κ) / 2 :=
    div_nonneg (mul_nonneg hx.le (exp_pos _).le) (by norm_num)
  have h1 : card * (x * exp (-κ) / 2) ≤ exp κ * (x * exp (-κ) / 2) :=
    mul_le_mul_of_nonneg_right hcard hn
  have h2 : exp κ * (x * exp (-κ) / 2) = x / 2 := by
    have h3 : exp κ * exp (-κ) = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]
    calc exp κ * (x * exp (-κ) / 2) = (exp κ * exp (-κ)) * x / 2 := by ring
      _ = x / 2 := by rw [h3,one_mul]
  linarith only [h1,h2,hx]

variable {p d C : ℕ} {w t : ℝ} {I : Box} {U : Fiber I d}

section chart
variable {A : Chart p w U}

/-- A pair system is matched with the hidden space of the whole window, on
the box of the long variables, for every value of the frozen variables. -/
def WinMatched (A : Chart p w U) (L : ℝ) (keep : Fin A.total → Prop) (a : Pt I.n → ℝ) (V : Progressions A.total)
    {d' k' f' : ℕ} {F : Test d' k'} {b : ℝ} (D : DJ.Expansion F (b^2))
    (Q : DH.Pairs I.n d' k' f') (R : Drawn A) (g : Orbit A.total d' k') : Prop :=
  ∀ w₀ : Pt (frozenCount keep),
    Q.Matched F.G (Signal.hidden D V.support (a ∘ R.R.site) g.X g.Z)
      (Groups.head (restrict V (frontEquiv keep))).box L
      (keepPath ((siteOf R.R).perm (frontEquiv keep))
        (Groups.head (restrict V (frontEquiv keep))) w₀)
      (keepOrbit (permOrbit g (frontEquiv keep))
        (Groups.head (restrict V (frontEquiv keep))) w₀)

/-- DS section 2, the pigeonhole: if a property `Wn` of a sample and an orbit
has probability at least `c`, then for one fixed valid pair system `Q'` the
samples with an orbit that has the property and is matched with `Q'` keep a
share of that probability. -/
theorem window_listed {Q₀ : Rule (Drawn A)} {b bm L c : ℝ} {keep : Fin A.total → Prop} {a : Pt I.n → ℝ}
    (hbm : (10:ℝ)^600 ≤ bm) (hb0 : 0 ≤ b) (hb : b ≤ bm) (hL : 2 * bm^52500 ≤ L)
    (hW : WindowFactors Q₀ bm (Signal.cutoff b) L keep a)
    (V : Progressions A.total) (hV : DI.Slice bm A.box V)
    {d' k' : ℕ} (F : Test d' k') (hF : Data F bm) (D : DJ.Expansion F (b^2))
    (Wn : Drawn A → Orbit A.total d' k' → Prop)
    (hc : 2 * exp (-(bm^2/2)) < c) (hp : c ≤ Q₀.prob (fun R => ∃ g, Wn R g)) :
    ∃ (f' : ℕ) (Q' : DH.Pairs I.n d' k' f'), (f':ℝ) ≤ (bm^35)^320 ∧ Q'.Valid F.G L ∧
      (c - 2 * exp (-(bm^2/2))) * exp (-(listCost (bm^35))) / 2 *
          exp (-(price d' f' k' L)) / 2 <
        Q₀.prob (fun R => ∃ g, Wn R g ∧ WinMatched A L keep a V D Q' R g) := by
  obtain ⟨n₀,H,bad,hcount,hdat,hbad,hrows⟩ := hW
  have hx : (100:ℝ) ≤ bm := hundred_of_big hbm
  have hx1 : (1:ℝ) ≤ bm := by linarith only [hx]
  have hb35 : bm ≤ bm^35 := le_self_pow₀ hx1 (by norm_num)
  have h35 : (100:ℝ) ≤ bm^35 := hx.trans hb35
  have a3 := pstep hx (show 0 < 52500 by norm_num)
  rw [pow_zero] at a3
  have hL1 : (1:ℝ) ≤ L := by linarith only [a3,hL]
  have h1 : c - 2 * exp (-(bm^2/2)) ≤ Q₀.prob (fun R => (∃ g, Wn R g) ∧ ¬ bad R) :=
    (sub_le_sub hp hbad).trans (Rule.discard Q₀ _ _)
  have hpos : 0 < c - 2 * exp (-(bm^2/2)) := by linarith only [hc]
  have hsmall := menu_small h35 (list_small hx hcount hdat)
  have hk35 : (k':ℝ) ≤ bm^35 := hF.central.trans hb35
  have hcard := hsmall.option_count d' h35 hk35
  obtain ⟨Qp,hQp,hq1⟩ := Rule.pigeonhole (Q := Q₀)
    (s := options d' k' (menu (listSeries H) (bm^35)) (bm^35))
    (P := fun R => (∃ g, Wn R g) ∧ ¬ bad R)
    (fun (Qp : DH.Partners I.n d' k') (R : Drawn A) => ∃ g, Wn R g ∧
      ∃ R₁, (Qp.2.replaceRows R₁).Valid F.G L ∧
        WinMatched A L keep a V D (Qp.2.replaceRows R₁) R g)
    (fun R hR hP => by
      obtain ⟨⟨g,hg⟩,hnb⟩ := hP
      obtain ⟨Qp,hQp,R₁,hv,hm⟩ :=
        window_matched hx hb0 hb hL hcount hdat (hrows R hR hnb) V hV F hF D g
      exact ⟨Qp,hQp,g,hg,R₁,hv,hm⟩)
    (lt_of_lt_of_le (pigeon_room hcard hpos) h1)
  have hadm : ((Qp.2.admissible F.G L).card:ℝ) ≤ exp (price d' Qp.1 k' L) :=
    le_trans (Nat.cast_le.mpr (card_filter_le _ _)) (book_card d' Qp.1 k' hL1)
  have hpos2 : 0 < (c - 2 * exp (-(bm^2/2))) * exp (-(listCost (bm^35))) / 2 :=
    div_pos (mul_pos hpos (exp_pos _)) (by norm_num)
  obtain ⟨Cd,hCd,hq2⟩ := Rule.pigeonhole (Q := Q₀) (s := Qp.2.admissible F.G L)
    (P := fun R => ∃ g, Wn R g ∧ ∃ R₁, (Qp.2.replaceRows R₁).Valid F.G L ∧
      WinMatched A L keep a V D (Qp.2.replaceRows R₁) R g)
    (fun (Cd : Fin k' → DH.Catalogue.Code d' Qp.1) (R : Drawn A) => ∃ g, Wn R g ∧
      WinMatched A L keep a V D (Qp.2.encoded Cd) R g)
    (fun R _ hP => by
      obtain ⟨g,hg,R₁,hv,hm⟩ := hP
      obtain ⟨Cd,hcb,hCv,ha⟩ := hv.encode
      exact ⟨Cd,Finset.mem_filter.mpr ⟨hcb,hCv⟩,g,hg,
        fun w₀ => (hm w₀).transport le_rfl (R₁ := fun i => unpack (Cd i)) ha⟩)
    (lt_of_lt_of_le (pigeon_room hadm hpos2) hq1.le)
  exact ⟨Qp.1,Qp.2.encoded Cd,hsmall.size_bound d' h35 hk35 Qp hQp,
    (Finset.mem_filter.mp hCd).2,hq2⟩

end chart

end DX
end FourTerm
