module

public import FourTermBound.DVDFOneComponent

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

omit [Fintype β] [DecidableEq β] [DecidableEq α] [DecidableEq δ] in
lemma bilinear (m : Measure Ω) (n : Measure Ξ) (μ : κ → Measure δ)
    (a : Ω → ℝ) (b : Ξ → ℝ) (f : Ω → (κ → δ) → ℝ) (g : Ξ → (κ → δ) → ℝ)
    (z : κ → δ) :
    total μ univ (fun w =>
      mass m (fun x => a x*f x w) * mass n (fun y => b y*g y w)) z =
    mass m (fun x => a x * mass n (fun y => b y *
      total μ univ (fun w => f x w*g y w) z)) := by
  have he (w : κ → δ) :
      mass m (fun x => a x*f x w) * mass n (fun y => b y*g y w) =
      mass m (fun x => a x * mass n (fun y => b y * (f x w*g y w))) := by
    simp only [mass,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    exact sum_congr rfl fun y _ => by ring
  simp_rw [he]
  rw [total_mass μ _ m (fun x w => a x * mass n (fun y => b y * (f x w*g y w)))]
  simp only [scale]
  exact congrArg (mass m) (funext fun x => congrArg (a x * ·) (by
    rw [total_mass μ _ n (fun y w => b y * (f x w*g y w))]
    simp only [scale]))

omit [Fintype β] in
theorem term_formula (P : Link Ω Ξ β α δ) (a : Ω → ℝ) (b : Ξ → ℝ) (hu : Injective u) :
    term P.μ P.ν P.K P.m P.X a P.n P.Y b P.z P.y u =
      P.localTerm (univ.image u) a b := by
  rw [term]
  simp_rw [mix_one]
  unfold coeff
  rw [bilinear P.m P.n _ a b (fun x z =>
    ∏ i, mass (P.K (u i) (z i)) (kernel (P.μ (u i)) (P.X x (u i))))
    (fun q => feature P.ν u (P.Y q))]
  simp only [localTerm,one_component,prod_image hu.injOn]

omit [Fintype β] [DecidableEq β] in
lemma local_empty (P : Link Ω Ξ β α δ) (a : Ω → ℝ) (b : Ξ → ℝ) :
    P.localTerm ∅ a b = mass P.m a * mass P.n b := by
  simp only [localTerm,prod_empty,mul_one,mass,sum_mul,mul_assoc]


end Link
end DF.Tensor
end FourTerm
