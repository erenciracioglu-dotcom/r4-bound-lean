module

public import FourTermBound.DVDFPinnedBounds

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DF.Tensor
open Function
variable {α β δ κ Ω Ξ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq δ]
  [Fintype β] {a d : Ω → ℝ} {b : Ξ → ℝ} {B c C D : ℝ} {k : ℕ}

namespace Link
variable {P : Link Ω Ξ β α δ}

open Peel
variable {t : Finset β} {w : β → α} {y : β → δ} {j : ℕ} {l v : ℝ}

variable [Fintype κ] [DecidableEq κ] {u : κ → β} {i : β} {x : Ω} {q : Ξ}

/-- The centered density of a single coupled pair. -/
def entryAt (P : Link Ω Ξ β α δ) (i : β) (x : α) (y : δ) :=
  mass (P.ν i) (fun u =>
    mass (P.K i u) (kernel (P.μ i) x) * kernel (P.ν i) y u)

def localTerm (P : Link Ω Ξ β α δ) (t : Finset β) (a : Ω → ℝ) (b : Ξ → ℝ) :=
  mass P.m fun x => a x * mass P.n fun q => b q *
    ∏ i ∈ t, P.entryAt i (P.X x i) (P.Y q i)

omit [Fintype β] [DecidableEq β] [DecidableEq δ] in
lemma mix_one (P : Link Ω Ξ β α δ) (u : κ → β) (a : Ω → ℝ) (z : κ → δ) :
    mix (P.K ∘ u) univ (coeff P.μ P.m P.X a u) (P.z ∘ u) z =
    mass P.m (fun x => a x * ∏ i, mass (P.K (u i) (z i))
      (kernel (P.μ (u i)) (P.X x (u i)))) := by
  unfold mix coeff
  rw [total_mass _ univ P.m (fun x w => a x * feature P.μ u (P.X x) w)]
  simp only [scale]
  exact congrArg (mass P.m) (funext fun x => congrArg (a x * ·)
    (factor_sum _ univ (fun i => kernel (P.μ (u i)) (P.X x (u i))) _))

omit [Fintype β] [DecidableEq β] in
lemma one_component (P : Link Ω Ξ β α δ) (u : κ → β) (x : Ω) (q : Ξ) :
    total (P.ν ∘ u) univ (fun z =>
      (∏ i, mass (P.K (u i) (z i)) (kernel (P.μ (u i)) (P.X x (u i)))) *
        feature P.ν u (P.Y q) z) (P.y ∘ u) =
    ∏ i, P.entryAt (u i) (P.X x (u i)) (P.Y q (u i)) := by
  simp only [feature,← prod_mul_distrib]
  exact factor_sum _ univ (fun i b =>
    mass (P.K (u i) b) (kernel (P.μ (u i)) (P.X x (u i))) *
      kernel (P.ν (u i)) (P.Y q (u i)) b) _


end Link
end DF.Tensor
end FourTerm
