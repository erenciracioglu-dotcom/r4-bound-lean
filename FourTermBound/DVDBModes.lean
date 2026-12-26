module

public import FourTermBound.DVDBRetainSet

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DB
open CZ ShiftRoth DC Grid
open scoped ComplexConjugate
set_option exponentiation.threshold 4096
variable {G : Type} [Fintype G] [AddCommGroup G]
variable {Γ Λ : Finset (CharG G)} {a L b r u w K p v t ε : ℝ}
variable {A C U P Z : Finset G} {m n : ℕ}
variable {x y h : G}
variable {φ : Vec m → ℝ} {γ : G → Vec m} {χ : CharG G} {T f g : G → ℝ}

variable {d : G → ℝ} {Ω : Finset (CharG G)}

lemma tiny_product (ha : 10^6 ≤ a) (hp : 1 ≤ p) {X Y W : ℝ}
    (hy : 0 ≤ Y) (hw : 0 ≤ W)
    (hx' : X ≤ exp (2*p)) (hy' : Y ≤ 1) (hw' : W ≤ 2)
    (hc : X ≤ exp (-300*a*p) ∨ Y ≤ exp (-300*a*p) ∨ W ≤ exp (-300*a*p)) :
    X*Y*W ≤ exp (-200*a*p) := by
  have hh : 2 ≤ exp (2*p) := by linarith only [hp,add_one_le_exp (2*p)]
  have he := hw'.trans hh
  have hu := hy'.trans (show 1 ≤ exp (2*p) by linarith only [hh])
  have hv := mul_le_mul_of_nonneg_right ha (show 0 ≤ p by linarith only [hp])
  rcases hc with h|h|h
  · apply (mul_le_mul (mul_le_mul h hu hy (exp_pos _).le) he hw (by positivity)).trans
    rw [← exp_add,← exp_add]
    exact exp_monotone (by linarith only [hv,hp])
  · apply (mul_le_mul (mul_le_mul hx' h hy (exp_pos _).le) he hw (by positivity)).trans
    rw [← exp_add,← exp_add]
    exact exp_monotone (by linarith only [hv,hp])
  apply (mul_le_mul (mul_le_mul hx' hu hy (exp_pos _).le) h hw (by positivity)).trans
  rw [← exp_add,← exp_add]
  exact exp_monotone (by linarith only [hv,hp])

lemma triple (ha : 10^6 ≤ a) (hp : 1 ≤ p) (hz : Z.Nonempty) (hu : U.Nonempty)
    (hd : ∀ x, |d x| ≤ exp (2*p))
    (hc : ∀ χ ∈ retainSet a p d Z, ‖spec U χ-1‖ ≤ exp (-300*a*p))
    (χ : CharG G) :
    ‖transform d χ‖ * ‖spec Z χ‖^⌈1000*a*p⌉₊ * ‖spec U χ-1‖ ≤ exp (-200*a*p) := by
  apply tiny_product ha hp (by positivity) (norm_nonneg _)
    (transform_cap hd χ) (pow_le_one₀ (norm_nonneg _) (spec_bound hz χ)) (oscillation hu χ)
  by_cases hi : significant a p d χ
  · by_cases hb : 1/2 ≤ ‖spec Z χ‖
    · exact Or.inr (Or.inr (hc χ (mem_filter.mpr ⟨mem_univ _,hi,hb⟩)))
    exact Or.inr (Or.inl (small_factor a p (norm_nonneg _) (le_of_not_ge hb)))
  exact Or.inl (le_of_not_gt hi)

lemma per_mode (ha : 10^6 ≤ a) (hp : 1 ≤ p) (hz : Z.Nonempty) (hu : U.Nonempty)
    (hd : ∀ x, |d x| ≤ exp (2*p)) (ht : Capped T 1)
    (hc : ∀ χ ∈ retainSet a p d Z, ‖spec U χ-1‖ ≤ exp (-300*a*p))
    (χ : CharG G) :
    ‖transform d χ * conj (transform (fun x => blend U (repeatAvg Z T (passes a p)) x -
      repeatAvg Z T (passes a p) x) χ)‖ ≤ exp (-200*a*p)*‖spec Z χ‖^2 := by
  rw [norm_mul,Complex.norm_conj,transform_diff,passes,pow_add]
  have he := transform_cap (f:=T) (b:=1) (fun x => by rw [abs_of_nonneg (ht.1 x)]; exact ht.2 x) χ
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (by positivity : 0 ≤ exp (-200*a*p)) he)
    (sq_nonneg ‖spec Z χ‖))
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (triple ha hp hz hu hd hc χ) (norm_nonneg _)) (sq_nonneg _))
  exact le_of_eq (by ring)
end DB
end FourTerm
