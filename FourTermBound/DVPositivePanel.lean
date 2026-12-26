module

public import FourTermBound.DVPackedMean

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

variable {G : Panel A} {b' : ℝ} {β : Type} (s : Finset β) (L : β → Segment A b')
    (c : β → ℝ)

def offset (z : ℝ) (G : Panel A) : Panel A := fun u v r e t => 1 + z * G u v r e t

structure UnitPanel (G : Panel A) : Prop where
  per : Periodic G
  meas : ∀ u v r, Measurable (Function.uncurry (G u v r))
  cap : ∀ u v r e t, |G u v r e t| ≤ 1

lemma UnitPanel.reg (hg : UnitPanel G) : Regular G :=
  fun u v r => ⟨hg.meas u v r,fun e t => (hg.cap _ _ _ e t).trans (by norm_num)⟩

lemma UnitPanel.shift (hg : UnitPanel G) {z : ℝ} (hz : |z| ≤ 1) :
    Periodic (offset z G) ∧ Regular (offset z G) ∧ ∀ u v r e t, 0 ≤ offset z G u v r e t := by
  have hu (u v r e t) : |z * G u v r e t| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hg.cap _ _ _ _ _)).trans hz
  refine ⟨fun u v r t he => ?_,fun u v r => ⟨?_,fun e t => ?_⟩,fun u v r e t => ?_⟩
  · unfold offset
    rw [hg.per u v r t he]
  · exact measurable_const.add (measurable_const.mul (hg.meas u v r))
  · exact (abs_add_le _ _).trans (by linarith only [hu u v r e t,abs_one (α:=ℝ)])
  unfold offset
  linarith only [(abs_le.mp (hu u v r e t)).1]

lemma read_offset (hg : UnitPanel G) (z : ℝ) :
    J.read R h x (offset z G u v r) = J.read R h x (ones A u v r) +
      z * J.read R h x (G u v r) := by
  have hi (e) : J.lineRead R h x (offset z G u v r) e =
      J.lineRead R h x (ones A u v r) e + z * J.lineRead R h x (G u v r) e := by
    unfold lineRead sections inner offset ones
    split
    · let := J.law_finite R h x
      rw [integral_add (integrable_const _) ((J.inner_int R h x (hg.reg u v r) _).const_mul z),
        integral_const_mul]
      ring
    ring
  unfold read
  simp_rw [hi]
  rw [integral_add (J.line_expect R h x (G:=ones A u v r) valid_one).finite
    ((J.line_expect R h x (hg.reg u v r)).finite.const_mul z),integral_const_mul]

lemma mean_offset (hg : UnitPanel G) (z : ℝ) :
    J.labelMean R h x (offset z G) = J.labelMean R h x (ones A) + z * J.labelMean R h x G := by
  have hu (u v) : J.labeled R h x u v (offset z G) =
      J.labeled R h x u v (ones A) + z * J.labeled R h x u v G := by
    have h₁ : (fun r : Pt (J.raw R).m => J.read R h x (offset z G u v r)) =
        (fun r : Pt (J.raw R).m => J.read R h x (ones A u v r) + z * J.read R h x (G u v r)) :=
      funext (fun r => J.read_offset R h x u v r hg z)
    unfold labeled
    rw [h₁]
    have gen {n a m : ℕ} (D : System I.n n m a 0 0) (y : Pt a)
        (i : Pt n) (j : Pt m) (f g : Pt D.m → ℝ) :
        D.filterMean x y i j (fun r => f r + z*g r) =
          D.filterMean x y i j f + z*D.filterMean x y i j g := by
      have hh (P : Prop) [Decidable P] (r s : ℝ) :
          (if P then r+z*s else 0) = (if P then r else 0) + z * (if P then s else 0) := by
        split <;> simp
      simp only [System.filterMean,hh,avg.add,avg.mul]
      ring
    rw [gen]
    ring
  simp only [labelMean,hu,avg.add,avg.mul]

end Segment
end DN
end FourTerm
