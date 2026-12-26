module

public import FourTermBound.DVFixedRead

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

variable (Z : Window A) (L : Right Z) (hg : R.Good) (G : Factors Z.outputs)
  (a₁ : Pt I.n → ℝ) (M : Finset (Pt I.n → ℝ))
  {β : Type} (s : Finset β) (V : β → Segment A b) (c : β → Pt I.n → ℝ)


variable (g : Vec Z.item.d × Vec Z.item.k)

def baseTest (i : Pt I.n) := 1 + a₁ i * Z.item.F.read g
def fixedSet := ({fun _ => (1:ℝ),baseTest Z a₁ g} : Finset (Pt I.n → ℝ))

lemma fixed_list (hb : 100 ≤ b) (ha : ∀ i ∈ I.sites, |a₁ i| ≤ 1) :
    ListOK b (fixedSet Z a₁ g) := by
  refine ⟨mem_insert_self _ _,?_,?_⟩
  · have ht : (fixedSet Z a₁ g).card ≤ 2 := by
      exact (card_insert_le _ _).trans (by simp)
    exact (Nat.cast_le.mpr ht).trans (by push_cast;linarith only [hb,add_one_le_exp b])
  intro c hc i hi
  rcases mem_insert.mp hc with rfl | hc
  · norm_num
  obtain rfl := mem_singleton.mp hc
  obtain ⟨hx,hy⟩ := Z.item.F.cap g.1 g.2
  have hu : |a₁ i*Z.item.F.read g| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ Z.item.F.read g from hx)]
    exact (mul_le_of_le_one_right (abs_nonneg _) hy).trans (ha i hi)
  unfold baseTest
  constructor <;> linarith only [(abs_le.mp hu).1,(abs_le.mp hu).2]

def nearly :=
  ∀ x ∈ I.sites, ∀ z, a₁ x * Z.item.F.read z ≤
    a₁ x * Z.item.F.read g + DI.threshold (B p)/2

lemma fixed_score (hw : winning Z a₁ R) (he : nearly Z a₁ g) :
    1 + DI.threshold (B p)/2 ≤ avg Z.V.support (fun z => baseTest Z a₁ g (R.R.site z)) := by
  obtain ⟨u,hu⟩ := hw.2
  have hv : DI.threshold (B p) ≤ avg Z.V.support
      (fun z => a₁ (R.R.site z)*Z.item.F.read g + DI.threshold (B p)/2) := by
    apply hu.trans
    apply avg.mono
    intro z hz
    exact he _ (R.R.into (Z.fits.subset hz)) (u.X z,u.Z z)
  rw [avg.add,avg.const Z.V.present] at hv
  simp only [baseTest,avg.add,avg.const Z.V.present]
  linarith only [hv]

lemma fixed_prepared (hb : B p ≤ b) (hw : winning Z a₁ R) (he : nearly Z a₁ g) :
    Prepared b (fixedSet Z a₁ g) Z a₁ R := by
  refine ⟨hw,hw.1,flatRight Z,fixedFactors Z g,fixed_limited Z g,Unit,{()},
    fun _ => raiseTo Z hb,fun _ => baseTest Z a₁ g,entire Z hb,?_,?_,?_⟩
  · rw [sum_singleton]
    exact le_rfl
  · intro i _
    refine ⟨by simp [fixedSet],?_⟩
    intro x _ u v r s e t _
    rw [fixed_value]
    exact le_rfl
  rw [successful,sum_singleton]
  exact mul_le_mul_of_nonneg_left (fixed_score R Z a₁ g hw he) (Nat.cast_nonneg _)

end Segment
end DN
end FourTerm
