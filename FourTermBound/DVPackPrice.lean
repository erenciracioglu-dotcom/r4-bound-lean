module

public import FourTermBound.DVPositivePanel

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

variable {G : Pt I.n → Panel A} {b' : ℝ} {β : Type} (s : Finset β) (L : β → Segment A b')
  (c : β → Pt I.n → ℝ) (a₁ : Pt I.n → ℝ)

def scalarMean (a : Pt I.n → ℝ) := avg I.sites fun x => J.weight R h x * a x

def readMean (a : Pt I.n → ℝ) (G : Pt I.n → Panel A) :=
  avg I.sites fun x => base A x * a x * J.labelMean R h x (G x) / A.μ

lemma plain_read (a : Pt I.n → ℝ) :
    J.readMean R h a (fun _ => ones A) = J.scalarMean R h a := by
  apply avg.congr
  intro i _
  have he : J.labelMean R h i (ones A) = J.volumeAt R h i * J.labelsAt R i :=
    J.one_mean R h i
  rw [he,weight]
  ring

variable (hb : B p ≤ b') (hp : Packing J s L)
  (hn : ∀ i ∈ s, ∀ x ∈ I.sites, 0 ≤ c i x)
  (hv : ∀ x ∈ I.sites, UnitPanel (G x))
  (ha : ∀ x ∈ I.sites, |a₁ x| ≤ 1)
  (hl : ∀ i ∈ s, ∀ x ∈ I.sites, ∀ u v r, Major R x (L i) u v r
    (offset (a₁ x) (G x) u v r) (c i x))

include hb hp hn hv ha hl
theorem packed_read :
    ∑ i ∈ s, (L i).V.support.card * (L i).scalarMean R h (c i) ≤
      J.V.support.card * (J.scalarMean R h (fun _ => 1) + J.readMean R h a₁ G) := by
  simp_rw [← plain_read]
  unfold readMean
  rw [← avg.add]
  simp_rw [← avg.mul]
  rw [avg.commute_sum]
  apply avg.mono
  intro y hy
  obtain ⟨hg,hr,he⟩ := (hv y hy).shift (ha y hy)
  have ht := J.packed_mean R h y s L (fun i => c i y) hb hp
    (fun i hi => hn i hi y hy) hr he (fun i hi => hl i hi y hy) hg
  rw [J.mean_offset R h y (hv y hy)] at ht
  have hz := mul_le_mul_of_nonneg_left ht
    (div_nonneg (base_nn (A:=A) y) ((exp_pos _).le.trans A.mass))
  rw [mul_sum] at hz
  refine le_trans ?_ (hz.trans (le_of_eq ?_))
  swap; ring
  apply sum_le_sum
  intro i _
  exact le_of_eq (by ring)

end Segment
end DN
end FourTerm
