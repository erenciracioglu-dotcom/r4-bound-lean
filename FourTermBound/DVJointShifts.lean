module

public import FourTermBound.DVJointTranslate
public import FourTermBound.DVShiftAverage
public import FourTermBound.DVCoupledAverage

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DM
open Grid Local Fourier
variable {I : Box} {d n q : ℕ} {U : Fiber I d} {b : ℝ}

open Smoothing
variable {W : Kernel d} {r : ℝ}



namespace Joint
variable {F : Pt I.n → Vec I.n → Vec d → ℝ}

open MeasureTheory CX
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω → Vec d} {G : Pt I.n → Vec I.n → ℝ}

structure Integral (W : Kernel d) (μ : Measure Ω) (T : Ω → Vec d)
    (F : Pt n → Vec n → Vec d → ℝ) (G : Pt n → Vec n → ℝ) : Prop where
  inside : ∀ t, W.mem (T t)
  shift : ∀ x Y z, W.mem z → Expected μ (fun t => F x Y (z + T t)) (G x Y)

lemma integrate (h : Quality U (b^2)) (hb : 100 ≤ b)
    (hn : ((d+(I.n+I.n):ℕ):ℝ) ≤ b) (hp : 0 < q) (hs : 2*(q:ℝ) ≤ exp b)
    (hf : Joint U.W q b F) (hi : Integral U.W μ T F G) {z : Vec d} (hz : U.W.mem z) :
    |siteAvg U F z - avg I.sites (fun i => G i (normalized I i))| ≤ exp (-(b^2)) := by
  have he := Expected.mean I.sites fun i _ =>
    hi.shift i (normalized I i) _ (plus (h.inside i) hz)
  rw [abs_sub_comm]
  apply he.close_to
  intro t
  simp only [add_assoc]
  exact translate h hb hn hp hs hf (plus hz (hi.inside t)) hz

namespace Integral
variable {F : Pt n → Vec n → Vec d → ℝ} {G : Pt n → Vec n → ℝ}
variable (hi : Integral W μ T F G) (hf : Joint W q b F)
include hi hf

lemma cap (x : Pt n) (Y : Vec n) : |G x Y| ≤ exp b := by
  have hz : W.mem 0 := by intro i; simp [rowValue]
  rw [← sub_zero (G x Y)]
  apply (hi.shift x Y 0 hz).close_to
  exact fun t => by rw [zero_add,sub_zero]; exact hf.cap _ _ _ (hi.inside _)

lemma regular {x x' : Pt n} {Y Y' : Vec n} (hx : Matches q x x')
    (hr : 0 ≤ r) (hy : ∀ i, |Y i-Y' i| ≤ r) :
    |G x Y - G x' Y'| ≤ exp b*r := by
  have hz : W.mem 0 := by intro i; simp [rowValue]
  have h₁ := hi.shift x Y 0 hz
  have h₂ := hi.shift x' Y' 0 hz
  rw [← h₁.value,← h₂.value,← integral_sub h₁.finite h₂.finite,← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le_const (C:=exp b*r) _).trans
  · simp
  apply Filter.Eventually.of_forall
  intro t
  rw [Real.norm_eq_abs,zero_add]
  apply hf.lip _ _ _ _ _ _ _ (hi.inside _) (hi.inside _) hr hx hy
  exact fun i => ⟨0,by simpa using hr⟩

lemma cyclic (Y : Vec n) : DQ.Cyclic q (fun x => G x Y) := by
  intro x x' hx
  have h := hi.regular hf hx (le_refl 0) (Y:=Y) (Y':=Y) (fun _ => by simp)
  exact sub_eq_zero.mp (by simpa using h)

lemma cont (x : Pt n) : Continuous (G x) := by
  have h : LipschitzWith ⟨exp b,(exp_pos _).le⟩ (G x) := by
    apply LipschitzWith.of_dist_le_mul
    intro Y Y'
    rw [Real.dist_eq]
    apply hi.regular hf (Matches.same q _) dist_nonneg
    intro i
    rw [← Real.norm_eq_abs,← Pi.sub_apply,dist_eq_norm]
    exact norm_le_pi_norm _ _
  exact h.continuous

end Integral
end Joint
end DM
end FourTerm
