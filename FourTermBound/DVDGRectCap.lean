module

public import FourTermBound.DVDGRectangle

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

omit [Fintype G] in
lemma one_diff_cap (s : Finset α) (v : α → G) (f : G → ℂ) (x u w : G)
    (a b : ℂ) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    avg s (fun i => (f (x+v i+u)*a * conj (f (x+v i+w)*b)).re) ≤
      ‖smooth s v (diff f (u-w)) (x+w)‖ := by
  have he : cavg s (fun i => f (x+v i+u)*a * conj (f (x+v i+w)*b)) =
      smooth s v (diff f (u-w)) (x+w) * (a*conj b) := by
    rw [smooth,← cavg.mul_right]
    apply cavg.congr
    intro i _
    rw [diff,map_mul,show x+w+v i+(u-w) = x+v i+u by abel,
      show x+w+v i = x+v i+w by abel]
    ring
  rw [← cavg.re,he]
  apply (Complex.re_le_norm _).trans
  rw [norm_mul,norm_mul,RCLike.norm_conj]
  exact mul_le_of_le_one_right (norm_nonneg _)
    ((mul_le_of_le_one_left (norm_nonneg _) ha).trans hb)

omit [Fintype G] in
lemma split_cap (hs : s.Nonempty) (q : Finset γ) (v : α → G) (w : γ → G)
    (f : G → ℂ) (x : G) (a : α → ℂ) (b : γ → ℂ)
    (ha : ∀ z ∈ s, ‖a z‖ ≤ 1) (hb : ∀ i ∈ q, ‖b i‖ ≤ 1) :
    ‖cavg s (fun z => a z * cavg q fun i => f (x + v z + w i) * b i)‖^2 ≤
      rectangle s q v w f x := by
  apply (second_c hs _).trans
  have he : avg s (fun z => ‖a z * cavg q (fun i => f (x + v z + w i) * b i)‖^2) ≤
      avg s (fun z => ‖cavg q (fun i => f (x + v z + w i) * b i)‖^2) := by
    apply avg.mono
    intro z hz
    rw [norm_mul]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_left (norm_nonneg _) (ha z hz)) _
  apply he.trans
  simp only [cavg.square]
  rw [swap_three]
  exact avg.mono fun i hi => avg.mono fun j hj => one_diff_cap _ _ _ _ _ _ _ _ (hb i hi) (hb j hj)

end DG
end FourTerm
