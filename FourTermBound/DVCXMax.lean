module

public import Mathlib.MeasureTheory.Integral.Pi
public import FourTermBound.DVWrap

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Local MeasureTheory
namespace CX
variable {a b m : ℕ} {L C : ℝ}

abbrev Trial (a b : ℕ) := Vec a × Vec b → ℝ

def Allowed (f : Trial a b) : Prop := Measurable f ∧ ∀ x, |f x| ≤ 1

structure Judge (a b : ℕ) where
  eval : Vec a → (Vec b → ℝ) → ℝ
  zero : ∀ y, eval y 0 = 0
  neg : ∀ y f, eval y (fun z => -f z) = -eval y f

def Judge.value (J : Judge a b) (f : Trial a b) (y : Vec a) :=
  J.eval y fun z => f (y,z)

lemma lip_measurable {g : Vec a → ℝ} (h : Lip g L) (hL : 0 ≤ L) : Measurable g := by
  have hl : LipschitzWith ⟨L,hL⟩ g := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq]
    apply h x y _ dist_nonneg
    intro i
    rw [← Real.dist_eq]
    exact dist_le_pi_dist x y i
  exact hl.continuous.measurable

lemma max_shift {x x' y y' r : ℝ} (hx : |x-x'| ≤ r) (hy : |y-y'| ≤ r) :
    |max x y - max x' y'| ≤ r := by
  rw [abs_le] at hx hy ⊢
  constructor
  · have h : max x' y' ≤ max x y+r :=
      max_le (by linarith only [hx,le_max_left x y]) (by linarith only [hy,le_max_right x y])
    linarith only [h]
  · have h : max x y ≤ max x' y'+r :=
      max_le (by linarith only [hx,le_max_left x' y']) (by linarith only [hy,le_max_right x' y'])
    linarith only [h]

/-- A bounded, regular scalar difference represented by a single joint test. -/
structure Profile (J : Judge a b) (C L : ℝ) (g : Vec a → ℝ) : Prop where
  cap : ∀ y, |g y| ≤ C
  lip : Lip g L
  signed : ∃ f : Trial a b, Allowed f ∧ J.value f = g

namespace Profile
variable {J : Judge a b} {g h : Vec a → ℝ}

lemma zero (hC : 0 ≤ C) (hL : 0 ≤ L) : Profile J C L 0 := by
  refine ⟨fun y => by simpa using hC,?_,0,⟨measurable_const,fun _ => by simp⟩,?_⟩
  · intro _ _ _ hr _
    simpa using mul_nonneg hL hr
  exact funext J.zero

lemma neg (hg : Profile J C L g) : Profile J C L (fun y => -g y) := by
  obtain ⟨f,hf,rfl⟩ := hg.signed
  refine ⟨fun y => by rw [abs_neg]; exact hg.cap y,?_,fun q => -f q,
    ⟨hf.1.neg,fun x => by rw [abs_neg]; exact hf.2 x⟩,?_⟩
  · intro x y r hr ht
    rw [neg_sub_neg,abs_sub_comm]
    exact hg.lip _ _ _ hr ht
  exact funext fun y => J.neg y fun z => f (y,z)

lemma join (hg : Profile J C L g) (hh : Profile J C L h) (hL : 0 ≤ L) :
    Profile J C L (fun y => max (g y) (h y)) := by
  refine ⟨fun y => ?_,?_,?_⟩
  · rcases le_total (g y) (h y) with e|e
    · rw [max_eq_right e]; exact hh.cap _
    rw [max_eq_left e]; exact hg.cap _
  · intro x y r hr ht
    exact max_shift (hg.lip x y _ hr ht) (hh.lip x y _ hr ht)
  obtain ⟨f,hf,hfg⟩ := hg.signed
  obtain ⟨k,hk,hkh⟩ := hh.signed
  refine ⟨fun q => if g q.1 ≤ h q.1 then k q else f q,⟨?_,?_⟩,?_⟩
  · exact Measurable.ite (measurableSet_le ((lip_measurable hg.lip hL).comp measurable_fst)
      ((lip_measurable hh.lip hL).comp measurable_fst)) hk.1 hf.1
  · intro q
    dsimp only
    split
    · exact hk.2 _
    exact hf.2 _
  funext y
  by_cases he : g y ≤ h y
  · simp only [Judge.value,ite_eq_left he,max_eq_right he]
    exact congrFun hkh y
  simp only [Judge.value,ite_eq_right he,max_eq_left (le_of_not_ge he)]
  exact congrFun hfg y

end Profile
end CX
end FourTerm
