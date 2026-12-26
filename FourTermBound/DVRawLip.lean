module

public import FourTermBound.DVShiftPrice
public import FourTermBound.DVLipBudget

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local MeasureTheory
attribute [local irreducible] B P T rank E
namespace DT
variable {p d m k C : ℕ} {w t δ : ℝ} {I : Box} {U : Fiber I d} {S : Setup p w U m k}
    {O : Outputs S} {M : Modular O} {f : Pt I.n → ℝ}

open CX


def UnitBox {n : ℕ} (x : Vec n) := ∀ i, 0 ≤ x i ∧ x i ≤ 1

def UnitLip {n : ℕ} (g : Vec n → ℝ) (L : ℝ) :=
  ∀ x y, UnitBox x → UnitBox y → ∀ r : ℝ, 0 ≤ r → (∀ i, |x i-y i| ≤ r) →
    |g x-g y| ≤ L*r

namespace RealSection
variable (R : RealSection O) (M : Modular O)

/-- The dependence on the reindexed long labels asserted in DS (2).
Only a horizontal size bound is needed. -/
structure LeftBound : Prop where
  size : ∀ e ∈ R.used M, ∀ z, UnitBox z → Bounded (R.leftAt M e z).1 (reserveLip p)
  change : ∀ e ∈ R.used M, ∀ x y, UnitBox x → UnitBox y → ∀ r : ℝ, 0 ≤ r →
    (∀ i, |x i-y i| ≤ r) →
    Bounded ((R.leftAt M e x).1 - (R.leftAt M e y).1) (reserveLip p*r) ∧
    Bounded ((R.leftAt M e x).2 - (R.leftAt M e y).2) (reserveLip p*r)

/-- The DR §2 estimate for all bounded Lipschitz tests on the input cube. -/
def FiberLip : Prop :=
  ∀ g : Vec R.ℓ → ℝ, Measurable g → (∀ z, |g z| ≤ 1) → UnitLip g (reserveLip p^10) →
    Lip (fun y => ∫ z, g z ∂R.fiber y) (reserveLip p^20)

lemma sample_lip (h : R.LeftBound M) (hx : 100 ≤ B p)
    (e : Fixed M) (he : e ∈ R.used M) :
    UnitLip (fun z => R.sample M e z 0) (reserveLip p^10) := by
  intro z z' hz hz' r hr hzz
  have hp : 0 ≤ reserveLip p := (exp_pos _).le
  obtain ⟨hu,hv⟩ := h.change e he _ _ hz hz' r hr hzz
  dsimp only
  rw [sample_zero,sample_zero]
  apply (S.data.left _ _ _ hp (h.size e he z hz) (mul_nonneg hp hr) hu hv).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((priceBounds hx).left_bound (by linarith only [hx])) hr

end RealSection

namespace Readout
variable {R : RealSection O} (W : Readout R M)

lemma original_eq (hK : Disintegrates R.law R.out R.fiber) (e : Fixed M) :
    W.original e = fun y => ∫ z, R.sample M e z 0 ∂R.fiber y := by
  funext y
  apply integral_congr_ae
  apply (hK.on_output y).mono
  intro z hz
  have h0 : mat W.A (0 : Vec O.a) = 0 := by funext i; simp [mat]
  dsimp only
  rw [W.reads e _ _,hz,sub_self,h0]
  rfl

lemma original_lip (hK : Disintegrates R.law R.out R.fiber) (hx : 100 ≤ B p)
    (hl : R.LeftBound M) (hf : R.FiberLip) (e : Fixed M) (he : e ∈ R.used M) :
    Lip (W.original e) (reserveLip p^20) := by
  rw [W.original_eq hK e]
  apply hf _ _ (fun z => R.cap M _ _ _ _ z _) (R.sample_lip M hl hx e he)
  have h0 : mat W.A (0 : Vec O.a) = 0 := by funext i; simp [mat]
  have heq : (fun z => R.sample M e z 0) = fun z => W.F e (R.out z,W.Q z) := by
    funext z
    rw [W.reads e _ _,sub_self,h0]
    rfl
  change Measurable (fun z => R.sample M e z 0)
  rw [heq]
  exact (W.allowed e).1.comp (hK.measurable.prodMk W.measurable)

end Readout
end DT
end FourTerm
