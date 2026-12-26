module

public import FourTermBound.DVPairDelta
public import FourTermBound.DVRectangle

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Cubes
namespace Series
open DM Cubes.Count
variable {j n l m q L : ℕ} {a b h t N S R : ℝ}
variable {ν : Pos j → ℝ} {s t' : Finset (Col j)} {f g : Col j → ℂ}

lemma entry (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ x, ‖g x‖ ≤ 1)
    (h : exp (-(16*a+b)) ≤ ‖bilinear (pool j L) (pool j L) ν f g‖) (i : Pos j) :
    ∃ α β : ℕ → ℂ, (∀ u, ‖α u‖ ≤ 1) ∧ (∀ v, ‖β v‖ ≤ 1) ∧
      exp (-(16*a+b)) ≤ ‖cavg (range (2*L+1)) (fun y => cavg (range (2*L+1))
        (rectangle (ν i) α β y))‖ := by
  obtain ⟨x,y,hxy⟩ := many_directions (probe i).1 (probe i).2 (kernel ν f g) h
  let X := line L x (probe i).1
  let Y := line L y (probe i).2
  let α := fun u => f (X u) * wave (phase ν (X u) (Y 0))
  let β := fun v : ℕ => g (Y v) * wave (v * phase ν (X 0) (unitAt (probe i).2))
  refine ⟨α,β,fun u => ?_,fun v => ?_,?_⟩
  · simpa only [α,norm_mul,wave.norm,mul_one] using hf (X u)
  · simpa only [β,norm_mul,wave.norm,mul_one] using hg (Y v)
  simp_rw [avg_band] at hxy
  have he (u v : ℕ) : kernel ν f g (X u) (Y v) = rectangle (ν i) α β u v := by
    unfold kernel X Y
    rw [delta]
    simp only [wave.add,rectangle,α,β,X,Y,tone]
    ring
  have hh (u : ℕ) : rectangle (ν i) α β u = fun v => kernel ν f g (X u) (Y v) :=
    funext fun v => (he u v).symm
  simp_rw [hh]
  exact hxy

lemma inv (ha : 100 ≤ a) (hb : 0 ≤ b)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ x, ‖g x‖ ≤ 1)
    (h : exp (-(16*a+b)) ≤ ‖bilinear (pool j L) (pool j L) ν f g‖)
    (hl : exp (40*(a+b))^3 ≤ ((2*L+1:ℕ):ℝ)) (i : Pos j) :
    ∃ (q : ℕ) (z : ℤ), 0 < q ∧ (q:ℝ) ≤ 2*exp (40*(a+b)) ∧
      ((2*L+1:ℕ):ℝ) * ((2*L+1:ℕ):ℝ) * |q*ν i-z| ≤ exp (40*(a+b))^3 := by
  obtain ⟨α,β,hα,hβ,h'⟩ := entry hf hg h i
  have hr : 1 ≤ exp (40*(a+b)) := one_le_exp (by linarith)
  refine rectangle_inverse hr hl ((le_self_pow₀ hr (by decide : (3:ℕ) ≠ 0)).trans hl)
    hα hβ (le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le h' 2))
  rw [div_le_iff₀ (exp_pos _),← exp_nat_mul,← exp_add]
  push_cast
  linarith only [ha,hb,add_one_le_exp (2 * (-(16*a+b)) + 40*(a+b))]

end Series
end Cubes
end FourTerm
