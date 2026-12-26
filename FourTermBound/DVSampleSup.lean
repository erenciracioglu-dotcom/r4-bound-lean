module

public import FourTermBound.DVNearestSample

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
variable (J : Segment A b) (R : Drawn A)

open Parts
variable (Z : Window A) (L : Right Z) (hg : R.Good) (G : Factors Z.outputs)
  (a₁ : Pt I.n → ℝ) (N : Finset (Pt I.n → ℝ)) {M : ℕ}

open Menu DQ

variable (Y : Finset (SiteMaps Z)) {H : ℝ}
  (z z' : Mark A)



open Stretch
namespace Mark



variable (call : Call p C δ w t I f U)

variable {Z z Y G}

include call in
lemma at_sup (F : Form (rest p A.a + outside Z.setup))
    (hf : ∀ y ∈ Z.V.support,
      |F.eval (atLeft Z (atSample A y))| ≤ exp (Menu.cost p w)/2)
    (hz : inside z (source Z)) : |F.eval (atLeft Z z)| ≤ exp (Menu.cost p w) := by
  obtain ⟨v,hv,he⟩ := peak Z F
  obtain ⟨r,hr,hn⟩ := nearby_sample Z v call hv
  have hh := final_cost A.big w
  have hw := (joint_motion hh hv (sample_inside (source Z) hr) hn).variation F he hh.extends_far
  exact (he _ (in_domain Z z hz)).trans (max_bound hh.large (hf _ hr) hw)

include call in
lemma on_original (hf : ∀ y ∈ Z.V.support,
    let v := leftAt Z G (atSample A y)
    Bounded v.1 (exp (Menu.cost p w)/2) ∧ Bounded v.2 (exp (Menu.cost p w)/2))
    (hz : inside z (source Z)) :
    Bounded (leftAt Z G z).1 (exp (Menu.cost p w)) ∧
      Bounded (leftAt Z G z).2 (exp (Menu.cost p w)) :=
  ⟨fun i => at_sup call (G.left.X i) (fun y hy => (hf y hy).1 i) hz,
   fun i => at_sup call (G.left.Z i) (fun y hy => (hf y hy).2 i) hz⟩

lemma all_middle (hf : ∀ y ∈ Z.V.support, middleMap Z G (atSample A y) ∈ Y)
    (hz : inside z (source Z)) : middleMap Z G z ∈ Y := by
  obtain ⟨r,hr⟩ := (source Z).indices.present
  have ht := hf _ (swapped_mem (source Z) z r hz hr)
  have he : middleMap Z G (atSample A (swapped z r)) = middleMap Z G z := by
    unfold middleMap
    rw [swapped_u,swapped_v]
  rwa [he] at ht

end Mark

end Segment
end DN
end FourTerm
