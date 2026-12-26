module

public import FourTermBound.DVOneExpansion
public import FourTermBound.DVQuadraticSampling

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DI.Sample
namespace DG
variable {I J : Box} {n m d k D N : ℕ} {b L r ε δ η : ℝ} {U : Fin I.n → ℕ}
  {P : DI.Sample.Path n J.n} {w : Pt n → ℝ} {F : Test d k}
  {a : Pt J.n → ℂ} {R : Rule (DI.Sample.Path n J.n)}

namespace Term
variable (H : Term n) (S : Fejer.One H.F b L)

def part (u : Pt 1) (x : Pt n) := DJ.modeValue H.g u (S.T u) x

lemma close (ha : ∀ y, ‖a y‖ ≤ 1) (P : DI.Sample.Path n J.n) :
    ‖probeAverage J H.value P a - ∑ u ∈ S.freq, probeAverage J (H.part S u) P a‖ ≤ exp (-L) := by
  have he : ∑ u ∈ S.freq, probeAverage J (H.part S u) P a =
      cavg J.sites (fun y => (∑ u ∈ S.freq, H.part S u (site P y))*a y) := by
    simp only [probeAverage,cavg,sum_mul,div_eq_mul_inv]
    rw [sum_comm]
  rw [he]
  apply cavg.dist ⟨_,J.origin⟩
  intro y _
  rw [← sub_mul,norm_mul]
  apply (mul_le_of_le_one_right (norm_nonneg _) (ha y)).trans
  exact S.estimate (H.g.X (site P y)) (H.g.Z (site P y))

lemma obtain_row (ha : ∀ y, ‖a y‖ ≤ 1) (hη : 0 ≤ η)
    (hp : exp (-L) + exp (20*L)*η < ‖probeAverage J H.value P a‖) :
    ∃ u ∈ S.freq, η ≤ ‖probeAverage J (H.part S u) P a‖ := by
  by_contra! hn
  let s := ∑ u ∈ S.freq, probeAverage J (H.part S u) P a
  have hs : ‖s‖ ≤ exp (20*L)*η := by
    apply (norm_sum_le _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right S.count hη)
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun u hu => (hn u hu).le
  apply hp.not_ge
  calc
    _ = ‖probeAverage J H.value P a - s + s‖ := by rw [sub_add_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add (H.close S ha P) hs)

end Term

end DG
end FourTerm
