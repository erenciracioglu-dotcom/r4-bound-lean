module

public import FourTermBound.DVDGPathCube
public import FourTermBound.DVDGMeanError
public import FourTermBound.DVDGCharacters

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DI.Sample
namespace DG
variable {n m p d N D k u l : ℕ} {I J : Box} {b R : ℝ}


variable {z w y : Pair} {s : Finset Pair}

variable {U : Fin I.n → ℕ} {i : Fin I.n} {x x' : Pt I.n}


namespace Axes
variable (A B C : Axes m) (V : Progressions m)
  {P : DI.Sample.Path I.n m} {F : Padded I → ℂ} {δ L η : ℝ}

def cost3 (I : Box) (F : Padded I → ℂ) (Y W Z : Block I.n) :=
  avg univ (cuboid (A.window V) (B.window V) (C.window V)
    (shift I V.step W) (shift I V.step Z) (shift I V.step Y) F)

lemma bound3 (I : Box) (F : Padded I → ℂ) (W : Slopes I.n m) :
    avg I.sites (fun x => A.loss B C V I F (W,x)) ≤
      (4:ℝ)^I.n * A.cost3 B C V I F (C.gather W) (A.gather W) (B.gather W) := by
  unfold loss
  rw [avg.commute]
  apply avg.bound V.box.present
  intro y _
  exact root_bound I (cuboid (A.window V) (B.window V) (C.window V)
    (shift I V.step (A.gather W)) (shift I V.step (B.gather W))
    (shift I V.step (C.gather W)) F)
    (cuboid_nonneg _ _ _ _ _ _ _) (motion W (V.point (A.foot B C y)))

lemma average3 (hab : A.Separate B) (hac : A.Separate C) (hbc : B.Separate C)
    (I : Box) (U : Fin I.n → ℕ) (F : Padded I → ℂ) :
    (rule I m U).apply (A.loss B C V I F) ≤
      (4:ℝ)^I.n * avg (columns U) (fun Y => avg (columns U)
        (fun W => avg (columns U) (A.cost3 B C V I F Y W))) := by
  rw [path_avg,← A.read_three B C hab hac hbc (A.cost3 B C V I F),← avg.mul]
  exact avg.mono (fun _ _ => A.bound3 B C V I F _)

lemma estimate3 (hab : A.Separate B) (hac : A.Separate C) (hbc : B.Separate C)
    {ε μ M θ K : ℝ}
    (ha : Spread (A.window V) (columns U) (shift I V.step) δ L)
    (hb : Spread (B.window V) (columns U) (shift I V.step) μ M)
    (hc : Spread (C.window V) (columns U) (shift I V.step) θ K)
    (hε : 0 < ε) (hδ : 0 ≤ δ) (hμ : 0 ≤ μ) (hη : 0 ≤ η) (he : δ+ε*L ≤ η^2)
    (hf : ∀ x, ‖F x‖ ≤ 1) :
    (rule I m U).apply (A.loss B C V I F) ≤
    (4:ℝ)^I.n * (θ + K*(μ + M*η + (pairing I).cube F * (ε^4)⁻¹)) :=
  (A.average3 B C V hab hac hbc I U F).trans (mul_le_mul_of_nonneg_left
    (three_pairs (pairing I) (A.window_pos V) (B.window_pos V)
      (column_pos U) ha hb hc hε hδ hμ hη he hf) (by positivity))

end Axes

end DG
end FourTerm
