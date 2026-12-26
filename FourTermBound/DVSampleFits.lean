module

public import FourTermBound.DVSampleSup
public import FourTermBound.DVQuiet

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

open Parts
variable (Z : Window A) (L : Right Z) (hg : R.Good) (G : Factors Z.outputs)
  (a₁ : Pt I.n → ℝ) (N : Finset (Pt I.n → ℝ)) {M : ℕ}

open Menu DQ

variable (Y : Finset (SiteMaps Z)) {H : ℝ}
  (z z' : Mark A)



/-- Only the original input samples are tested in these three
requirements. No real intervals between samples enter here. -/
structure SampleFits (Z : Window A) (L : Right Z) (G : Factors Z.outputs)
    (Y : Finset (SiteMaps Z)) : Prop where
  denom : (L.q:ℝ) ≤ exp (Menu.cost p w)
  values : ∀ y ∈ Z.V.support,
    let v := leftAt Z G (Mark.atSample A y)
    Bounded v.1 (exp (Menu.cost p w)/2) ∧ Bounded v.2 (exp (Menu.cost p w)/2)
  middle : ∀ y ∈ Z.V.support, middleMap Z G (Mark.atSample A y) ∈ Y

variable {Z Y L G} (call : Call p C δ w t I f U)

include call in
theorem SampleFits.extend (hY : (Y.card:ℝ) ≤ exp (Menu.cost p w))
    (D : SampleFits Z L G Y) : Buffered (Menu.cost p w) Z L G Y := by
  have hb := fun z hz => Mark.on_original (z:=z) (G:=G) call D.values hz
  have hc := fun z hz => Mark.all_middle (z:=z) (G:=G) D.middle hz
  exact ⟨D.denom,hb,hc,fun _ _ hx hy hn =>
    (Mark.stable (final_cost A.big w) hx hy hn hY hc).symm,
    fun _ _ hx hy hn => Mark.left_motion (final_cost A.big w) hx hy hn hb⟩

def factorized (Y : Finset (SiteMaps Z)) (a : Pt I.n → ℝ) (R : Drawn A) :=
  winning Z a R ∧ ∃ (hg : R.Good) (L : Right Z) (G : Factors Z.outputs),
    SampleFits Z L G Y ∧ alignedScore R Z L hg G a

def factorization (Q : Rule (Drawn A)) :=
  ∀ (Z : Window A) (a : Pt I.n → ℝ), (∀ i ∈ I.sites, |a i| ≤ 1) →
    bothSigns I a → spreads Z →
    DI.threshold (B p) ≤ Q.prob (winning Z a) →
      ∃ Y : Finset (SiteMaps Z), (Y.card:ℝ) ≤ exp (Menu.cost p w) ∧
        exp (-(finalBudget p w)) ≤ Q.prob (factorized Y a)

include call in
theorem factorization.align {Q : Rule (Drawn A)} (hs : factorization Q) : alignment Q := by
  intro Z a ha hm hv hw
  obtain ⟨Y,hY,hp⟩ := hs Z a ha hm hv hw
  refine ⟨Y,hY,hp.trans (Rule.prob_mono ?_)⟩
  rintro R _ ⟨hr,hg,L,G,hf,he⟩
  exact ⟨hr,hg,L,G,hf.extend call hY,he⟩

lemma trivial_fit (Z : Window A) (g : Vec Z.item.d × Vec Z.item.k) :
    SampleFits Z (flatRight Z) (fixedFactors Z g) (constantFamily Z g) := by
  refine ⟨(constant_buffer Z g).small,?_,?_⟩
  · intro y _
    simp only [leftAt,Factors.value,fixedFactors,eval_constant]
    constructor <;> intro i <;> simp <;> positivity
  exact fun y hy => (constant_buffer Z g).common _ (Mark.sample_inside (source Z) hy)

end Segment
end DN
end FourTerm
