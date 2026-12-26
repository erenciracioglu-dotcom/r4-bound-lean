module

public import FourTermBound.DVDMGrid

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DM
open Grid Local Fourier
variable {I : Box} {d n : ℕ} {U : Fiber I d} {b : ℝ}

lemma real_tensor {α β : Type} (s : Finset α) (t : Finset β) (f : α → ℝ) (g : β → ℝ) :
    avg (s ×ˢ t) (fun y => f y.1 * g y.2) = avg s f * avg t g := by
  simp only [avg,sum_product,← mul_sum,← sum_mul,card_product,Nat.cast_mul,div_mul_div_comm]

variable {v L : ℝ} {F : Vec d → ℝ} {G : Vec I.n → ℝ}

/-- The normalized site comparison of DM with a spatial weight. -/
theorem product (h : Quality U b) (hF : Window F L) (hp : Prices d I.n v L b)
    (c : Vec d) (hg : ∀ x, 0 ≤ G x ∧ G x ≤ 1) (hl : Lip G L) :
    |avg I.sites (fun i => F (read v c (value U.C i)) * G (normalized I i)) -
      avg I.sites (fun i => F (read v c (value U.C i))) *
        avg I.sites (fun i => G (normalized I i))| ≤ exp (-(b^3)) := by
  have hs := separate h (joint_smooth hF hp c hg hl) (Y:=posn I) (fun j => posn_affine j)
  simp_rw [joint_at] at hs
  rw [real_tensor I.sites I.sites (fun i => F (read v c (value U.C i)))
    (fun i => G (folded (posn I i)))] at hs
  have he := avg.congr (s:=I.sites) (f:=fun i => G (folded (posn I i)))
    (g:=fun i => G (normalized I i)) fun i hi => congrArg G (at_posn hi)
  rw [he] at hs
  have he' := avg.congr (s:=I.sites)
    (f:=fun i => F (read v c (value U.C i)) * G (folded (posn I i)))
    (g:=fun i => F (read v c (value U.C i)) * G (normalized I i))
    (fun i hi => by rw [at_posn hi])
  rwa [he'] at hs

end DM
end FourTerm
