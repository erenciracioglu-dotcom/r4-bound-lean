module

public import FourTermBound.DVDGRectangle
public import FourTermBound.DVUniformDerivative

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open scoped ComplexConjugate
namespace DG
variable {G : Type} [AddCommGroup G] [Fintype G]



variable {α β : Type} {s : Finset α} {t : Finset β} {v : β → α → G} {δ L ε : ℝ}

open Pairing
variable {γ κ : Type} {q : Finset γ} {r : Finset κ} {w : κ → γ → G}
  {f : G → ℂ} {C : Pairing G} {μ M η : ℝ}

lemma rectangle_mean (s : Finset α) (q : Finset γ) (v : α → G) (w : γ → G) (f : G → ℂ) :
    avg univ (rectangle s q v w f) =
      avg q (fun i => avg q fun j => avg univ
        fun x => ‖smooth s v (diff f (w i-w j)) x‖) := by
  unfold rectangle
  rw [swap_three]
  apply avg.congr
  intro i _
  apply avg.congr
  intro j _
  exact avg_translate (fun x => ‖smooth s v (diff f (w i-w j)) x‖) (w j)

lemma rectangle_split (s : Finset α) (q : Finset γ) (t : Finset β) (r : Finset κ)
    (v : β → α → G) (w : κ → γ → G) (f : G → ℂ) :
    avg t (fun z => avg r fun y => avg univ (rectangle s q (v z) (w y) f)) =
    differences q r w (strength s t v f) := by
  rw [avg.commute]
  have he (y : κ) :
      avg t (fun z => avg univ (rectangle s q (v z) (w y) f)) =
      avg q (fun i => avg q fun j => strength s t v f (w y i-w y j)) := by
    simp only [rectangle_mean,strength]
    rw [swap_three]
  simp only [he,differences]
  rw [swap_three]

theorem two_pairs (hs : s.Nonempty) (ht : t.Nonempty)
    (hv : Spread s t v δ L) (hw : Spread q r w μ M)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hf : C.Flat f ε) (hp : power f ≤ 1)
    (hη : 0 ≤ η) (he : δ + ε * L ≤ η^2) :
    avg t (fun z => avg r fun y => avg univ (rectangle s q (v z) (w y) f)) ≤ μ + M*η := by
  rw [rectangle_split]
  apply (hw.nonnegative _ (fun _ => avg.nonneg fun _ _ =>
    avg.nonneg fun _ _ => norm_nonneg _) (strength_cap hs ht hp)).trans
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (uniform_strength hv ht hε hδ hf hp hη he) hw.positive) _

end DG
end FourTerm
