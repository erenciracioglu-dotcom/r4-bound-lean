module

public import FourTermBound.DVCXEnvelope
public import FourTermBound.DVTent
public import FourTermBound.DVExpected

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

open Smoothing
variable {s : ℝ}

def tentKernel {a : ℕ} (s : ℝ) (y : Vec a) := (s⁻¹)^a * shape s y

lemma tentKernel_nonneg (hs : 0 < s) (y : Vec a) : 0 ≤ tentKernel s y :=
  mul_nonneg (by positivity) (prod_nonneg fun i _ => (tent_range hs (y i)).1)

/-- The conditional law on the original variable includes the density of
the output, relative to Lebesgue measure. -/
structure Disintegrates (ν : Measure (Vec m)) (P : Vec m → Vec a)
    (K : Vec a → Measure (Vec m)) : Prop where
  measurable : Measurable P
  on_output : ∀ y, ∀ᵐ z ∂K y, P z = y
  split : ∀ f : Vec m → ℝ, Measurable f → (∀ z, |f z| ≤ 1) →
    Expected volume (fun y => ∫ z, f z ∂K y) (∫ z, f z ∂ν)

def diff (ν : Measure (Vec m)) (P : Vec m → Vec a) (K : Vec a → Measure (Vec m))
    (Q : Vec m → Vec b) (s : ℝ) : Judge a b where
  eval y f := (∫ z, f (Q z) ∂K y) - ∫ z, tentKernel s (y - P z)*f (Q z) ∂ν
  zero _ := by simp
  neg _ _ := by simp only [mul_neg,integral_neg]; ring

variable {ν : Measure (Vec m)} {P : Vec m → Vec a} {K : Vec a → Measure (Vec m)}
    {Q : Vec m → Vec b} {F : Trial a b}

def rawTrial (K : Vec a → Measure (Vec m)) (Q : Vec m → Vec b) (F : Trial a b) (y : Vec a) :=
  ∫ z, F (y,Q z) ∂K y

def smoothTrial (ν : Measure (Vec m)) (P : Vec m → Vec a) (Q : Vec m → Vec b)
    (s : ℝ) (F : Trial a b) (y : Vec a) :=
  ∫ z, tentKernel s (y-P z) * F (y,Q z) ∂ν

theorem raw_expected (hK : Disintegrates ν P K) (hQ : Measurable Q) (hF : Allowed F) :
    Expected volume (rawTrial K Q F) (∫ z, F (P z,Q z) ∂ν) := by
  have e : rawTrial K Q F = fun y => ∫ z, F (P z,Q z) ∂K y := by
    funext y
    exact integral_congr_ae ((hK.on_output y).mono fun z hz => by simp only [hz])
  rw [e]
  exact hK.split (fun z => F (P z,Q z)) (hF.1.comp (hK.measurable.prodMk hQ)) (fun _ => hF.2 _)

end CX
end FourTerm
