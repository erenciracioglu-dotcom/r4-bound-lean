module

public import FourTermBound.DVDNMixedHaar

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

namespace Common
variable {J J' : Box}

abbrev Potential (U : Fiber I d) (J : Box) := DM.Space U.W (Option (Fin J.n)) → ℝ

def move (U : Fiber I d) (e : J = J') (Φ : Potential U J) : Potential U J' :=
  e ▸ Φ

def options (p : ℕ) (I J : Box) (h : Bool) (i : Fin I.n) : Option (Fin J.n) → Finset ℤ
  | none => lattice (1/I.H i) (if h then 1/2 else 0)
      (if h then 1/2-4*tau (B p) else tau (B p))
  | some j => lattice ((J.H j:ℝ)/I.H i)
      (if h then (if j.val = i.val then tau (B p)/4 else 0) else 0)
      (if j.val < I.n+32 then jitter (tau (B p)) I.n else sigma p/(100*J.n))

lemma choices (A : Chart p w U) (h : Bool) : options p I A.box h = A.choices h := by
  funext i j
  cases j <;> rfl

def draw (call : Call p C δ w t I f U) (J : Box) (g : Pt I.n → ℝ) (Φ : Potential U J) :=
  avg (avg.rectangle (options p I J true)) fun X =>
    avg (avg.rectangle (options p I J false)) fun Y =>
      avg J.sites (fun z => g fun i => X i none + Y i none +
        ∑ j, (X i (some j)+Y i (some j))*z j) * Φ (DM.lifted call.ranked none (X+Y))

lemma equiv (A : Chart p w U) (call : Call p C δ w t I f U) (g : Pt I.n → ℝ)
    (Φ : Potential U A.box) :
    draw call A.box g Φ = (A.prior call).apply (fun u =>
      avg A.box.sites (g ∘ A.place u)*Φ (A.coefficients call u)) := by
  rw [A.prior_apply,draw,choices,choices]
  rfl

lemma moved (call : Call p C δ w t I f U) (g : Pt I.n → ℝ)
    (e : J = J') (Φ : Potential U J) :
    draw call J' g (move U e Φ) = draw call J g Φ := by
  subst J'
  rfl

end Common

namespace LiftLaw
variable (H : LiftLaw A) (call : Call p C δ w t I f U)

lemma common_mean (A' : Chart p w U) (e : A.box = A'.box) (g : Pt I.n → ℝ) :
    (A'.prior call).apply (fun u => avg A'.box.sites (g ∘ A'.place u) *
      Common.move U e H.density (A'.coefficients call u)) =
      (H.law call).apply (mean g) * H.normalizer call := by
  rw [H.mean_formula call,div_mul_cancel₀ _ (H.normalizer_pos call).ne',
    ← Common.equiv, Common.moved,Common.equiv]

lemma common_normalizer (A' : Chart p w U) (e : A.box = A'.box) :
    (A'.prior call).apply (fun u =>
      Common.move U e H.density (A'.coefficients call u)) = H.normalizer call := by
  have h := H.common_mean call A' e (fun _ => 1)
  unfold mean at h
  simp only [Function.comp_def,avg.const A'.box.present,avg.const A.box.present,
    H.law_full call,one_mul] at h
  exact h

end LiftLaw
end DN
end FourTerm
