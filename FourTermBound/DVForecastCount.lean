module

public import FourTermBound.DVLabelMean

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DN
variable {p d C : ℕ} {w t c δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

variable {n a l m : ℕ} {b : ℝ}

open DT

variable {A : Chart p w U}

open MeasureTheory CX
variable {q : ℕ}

open DS


open LiftLaw
namespace Segment
variable (J : Segment A b) (R : Drawn A) (h : RealSize p A.a)

variable (x : Pt I.n) (u : Pt A.small.n) (v : Pt A.large.n) (r : Pt A.longs)

open DQ

variable {G : Panel A} {b' : ℝ} (K : Segment A b')

abbrev Entries (A : Chart p w U) := Pt A.small.n → Pt A.large.n → Pt A.longs → ℝ

def cellTerm (G : Panel A) :=
  if J.sees u v r then J.vol * J.read R h x (G u v r) else 0

def scaleAt := if accepts R x u v r then price A x u v else 0

def bill (F : Entries A) :=
  (T p:ℝ)^A.longs * (cover p w:ℝ)^(I.n+A.a) *
    ∑ u ∈ J.smallPart.support, ∑ v ∈ J.large.support,
      avg (cube A.longs (cover p w)) fun r => scaleAt R x u v r * F u v r

def cells (G : Panel A) : Entries A := fun u v r => J.cellTerm R h x u v r G

lemma cell_sum (hg : Periodic G) (hu : u ∈ J.smallPart.support) (hv : v ∈ J.large.support) :
    (J.indices.support.card:ℝ) * J.labeled R h x u v G =
      (T p:ℝ)^A.longs * (cover p w:ℝ)^(I.n+A.a) *
        avg (cube A.longs (cover p w)) fun r =>
          scaleAt R x u v r * J.cells R h x G u v r := by
  have hh (r) : scaleAt R x u v r * J.cells R h x G u v r =
      J.vol * (price A x u v * J.portion R h x u v r G) := by
    unfold scaleAt cells cellTerm sees portion
    simp only [hu,hv,true_and]
    split_ifs <;> ring
  simp_rw [hh,avg.mul]
  rw [J.labeled_eq R h x u v hg]
  linear_combination -((cover p w:ℝ)^(I.n+A.a) * price A x u v *
    avg (cube A.longs (cover p w)) (fun r => J.portion R h x u v r G)) * J.volume_count

lemma count_mean (hg : Periodic G) :
    J.V.support.card * J.labelMean R h x G = J.bill R x (J.cells R h x G) := by
  have hs : (J.smallPart.support.card:ℝ) ≠ 0 := by
    exact_mod_cast (card_pos.mpr J.smallPart.present).ne'
  have hl : (J.large.support.card:ℝ) ≠ 0 := by
    exact_mod_cast (card_pos.mpr J.large.present).ne'
  rw [J.number,labelMean,avg,mul_assoc ((_ : ℝ)*_),mul_div_cancel₀ _ hs]
  unfold bill
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro u hu
  rw [avg,mul_assoc,mul_div_cancel₀ _ hl,mul_sum,mul_sum]
  exact sum_congr rfl (fun v hv => J.cell_sum R h x u v hg hu hv)

theorem extend_mean (hg : Periodic G) (hs : J.V.support ⊆ K.V.support) :
    J.V.support.card * J.labelMean R h x G = K.bill R x (J.cells R h x G) := by
  obtain ⟨hs₁,hs₂⟩ := J.in_parent K hs
  rw [J.count_mean R h x hg]
  unfold bill
  congr 1
  apply sum_subset_zero_on_sdiff hs₁
  · intro u hu
    have hh := (mem_sdiff.mp hu).2
    simp [cells,cellTerm,sees,hh,avg]
  intro u _
  apply sum_subset hs₂
  intro v _ hv
  simp [cells,cellTerm,sees,hv,avg]

end Segment
end DN
end FourTerm
