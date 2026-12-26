module

public import FourTermBound.DVXMidFactor

@[expose] public section

/-!
# The middle factor read in more labels than the frozen ones

Written by Claude (step C7 for `SampleContacts`; a generalization needed for
the assembly). In a chart the label variables can have sides as long as the
long variables (Astra's `Sheets.limit` allows `N^2 ≤ T^1000`), so not every
label can be frozen: a label with a long side has to be kept, as the DS note
does ("declare every parameter axis with log T_i < R^500 short"). The frozen
variables are then some of the labels, not all of them. The middle factor of
a window depends on the site and on the frozen variables. Here it is written
as a factor in the site and in a possibly larger list of labels, of which the
frozen variables are a selection `ρ`: `midFactorSel`, with
`midFactorSel_eval`: at a whole-number point it is `midMap` at the selected
labels. `selOrbit` reads an orbit along a selection of variables.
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

variable {n m' c d k : ℕ}

/-- An orbit read along a selection of the variables. -/
def selOrbit {M N : ℕ} (g : Orbit M d k) (sel : Fin M → Fin N) : Orbit N d k where
  X z := g.X (fun i => z (sel i))
  Z z := g.Z (fun i => z (sel i))
  aff j := (g.aff j).substitute (φ := fun (z : Pt N) (i : Fin M) => z (sel i))
    (fun i => FourTerm.Affine.coord (sel i))
  quad j := (g.quad j).substitute (φ := fun (z : Pt N) (i : Fin M) => z (sel i))
    (fun i => FourTerm.Affine.coord (sel i))

/-- The site variables stay, and frozen variable `t` is label `ρ t`. -/
def selMap (n : ℕ) (ρ : Fin m' → Fin c) : Fin (n + m') → Fin (n + c) :=
  Fin.addCases (fun i => Fin.castAdd c i) (fun t => Fin.natAdd n (ρ t))

lemma selMap_append (ρ : Fin m' → Fin c) (i : Pt n) (lab : Pt c) :
    (fun j => Fin.append i lab (selMap n ρ j)) = Fin.append i (fun t => lab (ρ t)) := by
  funext j
  cases j using Fin.addCases with
  | left a => simp only [selMap,Fin.addCases_left,Fin.append_left]
  | right a => simp only [selMap,Fin.addCases_right,Fin.append_right]

variable {H₀ : AddSubgroup (Vec k)} {F : Test d k} {K₀ : Vec d →ₗ[ℝ] Vec d} {q : ℕ}

/-- The middle piece as one factor in the site and a list of labels of which
the frozen variables are a selection. -/
theorem middle_factor_sel (hi : ∀ u v, F.G.cross (K₀ u) (K₀ v) ∈ H₀) (gs : Orbit n d k)
    (S : DK.Frame (d + k * (m' + 1))) (ξ : Fin (d + k * (m' + 1)) → Fin n → ℝ)
    (c₀ : Pt m') (ρ : Fin m' → Fin c) :
    ∃ Em : DS.Factor (n + c) d k, ∀ (i : Pt n) (lab : Pt c),
      Em.eval (Fin.append (asReal i) (asReal lab)) =
        midMap hi gs q S ξ c₀ (fun t => lab (ρ t)) i := by
  obtain ⟨Em,he⟩ := DH.to_factor (selOrbit
    (transOrbit (middleOrbit F.G gs q K₀ S ξ) (Fin.append (0 : Pt n) (-c₀))) (selMap n ρ))
  refine ⟨Em,fun i lab => ?_⟩
  have e1 : Fin.append i (fun t => lab (ρ t)) + Fin.append (0 : Pt n) (-c₀) =
      Fin.append i ((fun t => lab (ρ t)) - c₀) := by
    funext t
    cases t using Fin.addCases with
    | left a => simp only [Pi.add_apply,Fin.append_left,Pi.zero_apply,add_zero]
    | right a =>
      simp only [Pi.add_apply,Fin.append_right,Pi.neg_apply,sub_eq_add_neg]
  rw [asReal_append,he]
  show DH.pointAt (middleOrbit F.G gs q K₀ S ξ)
    ((fun j => Fin.append i lab (selMap n ρ j)) + Fin.append (0 : Pt n) (-c₀)) = _
  rw [selMap_append,e1]
  exact middleOrbit_at hi gs S ξ i ((fun t => lab (ρ t)) - c₀)

/-- The middle factor in the site and a list of labels of which the frozen
variables are the selection `ρ`. -/
def midFactorSel (hi : ∀ u v, F.G.cross (K₀ u) (K₀ v) ∈ H₀) (gs : Orbit n d k) (q : ℕ)
    (S : DK.Frame (d + k * (m' + 1))) (ξ : Fin (d + k * (m' + 1)) → Fin n → ℝ)
    (c₀ : Pt m') (ρ : Fin m' → Fin c) : DS.Factor (n + c) d k :=
  Classical.choose (middle_factor_sel (q := q) hi gs S ξ c₀ ρ)

theorem midFactorSel_eval (hi : ∀ u v, F.G.cross (K₀ u) (K₀ v) ∈ H₀) (gs : Orbit n d k)
    (q : ℕ) (S : DK.Frame (d + k * (m' + 1))) (ξ : Fin (d + k * (m' + 1)) → Fin n → ℝ)
    (c₀ : Pt m') (ρ : Fin m' → Fin c) (i : Pt n) (lab : Pt c) :
    (midFactorSel hi gs q S ξ c₀ ρ).eval (Fin.append (asReal i) (asReal lab)) =
      midMap hi gs q S ξ c₀ (fun t => lab (ρ t)) i :=
  Classical.choose_spec (middle_factor_sel (q := q) hi gs S ξ c₀ ρ) i lab

end DX
end FourTerm
