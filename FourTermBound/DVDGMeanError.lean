module

public import FourTermBound.DVDGPathError
public import FourTermBound.DVDGRoot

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
variable (A B : Axes m) (V : Progressions m)

variable {P : DI.Sample.Path I.n m} {F : Padded I → ℂ}

def score (I : Box) (F : Padded I → ℂ) (W Z : Block I.n) :=
  avg univ (rectangle (A.window V) (B.window V)
    (shift I V.step W) (shift I V.step Z) F)

lemma one_slope (I : Box) (F : Padded I → ℂ) (W : Slopes I.n m) :
    avg I.sites (fun x => A.error B V I F (W,x)) ≤
      (4:ℝ)^I.n * A.score B V I F (A.gather W) (B.gather W) := by
  unfold error
  rw [avg.commute]
  apply avg.bound V.box.present
  intro y _
  exact root_bound I (rectangle (A.window V) (B.window V)
    (shift I V.step (A.gather W)) (shift I V.step (B.gather W)) F)
    (fun _ => avg.nonneg fun _ _ => avg.nonneg fun _ _ => norm_nonneg _)
    (motion W (V.point (A.base B y)))

lemma average (h : A.Separate B) (I : Box) (U : Fin I.n → ℕ) (F : Padded I → ℂ) :
    (rule I m U).apply (A.error B V I F) ≤
      (4:ℝ)^I.n * avg (columns U) (fun W => avg (columns U) (A.score B V I F W)) := by
  rw [path_avg,← A.read_blocks B h U (A.score B V I F),← avg.mul]
  exact avg.mono (fun _ _ => A.one_slope B V I F _)

lemma mean_error (h : A.Separate B) {δ L μ M ε η : ℝ}
    (ha : Spread (A.window V) (columns U) (shift I V.step) δ L)
    (hb : Spread (B.window V) (columns U) (shift I V.step) μ M)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hf : (pairing I).Flat F ε) (hp : Pairing.power F ≤ 1)
    (hη : 0 ≤ η) (he : δ+ε*L ≤ η^2) :
    (rule I m U).apply (A.error B V I F) ≤ (4:ℝ)^I.n*(μ + M*η) :=
  (A.average B V h I U F).trans (mul_le_mul_of_nonneg_left
    (two_pairs (A.window_pos V) (column_pos U) ha hb hε hδ hf hp hη he) (by positivity))

end Axes

end DG
end FourTerm
