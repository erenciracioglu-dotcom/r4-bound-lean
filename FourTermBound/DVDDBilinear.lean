module

public import FourTermBound.DVDDTarget

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing
namespace DD
variable {d k m n f q D N : ℕ} {b r L B : ℝ} {I J : Box} {u : Pt k}
  {x y : Vec d} {G : Law d 1} {T : Vec d → ℂ}

open DH DI.Sample
variable {X : Line J.n d} {Z : Pt J.n → ℝ} {φ : Vec d → ℂ}

abbrev Bi (M : Type) [AddCommGroup M] [Module ℝ M] := M →ₗ[ℝ] M →ₗ[ℝ] ℝ

namespace Bi
variable {M : Type} [AddCommGroup M] [Module ℝ M]
  (F : Bi M) (A : Pt n →+ M)

def half (x : Pt n) : Vec 1 := fun _ => F (A x) (A x) / 2

lemma expand (x y : Pt n) :
    F (A x) (A y) = ∑ i, ∑ j, F (A (axis i)) (A (axis j)) * x i * y j := by
  calc
    _ = F (A (∑ i, x i • axis i)) (A (∑ i, y i • axis i)) :=
      congrArg₂ (fun a b => F (A a) (A b)) (split_point x) (split_point y)
    _ = _ := by
      simp only [map_sum,map_zsmul,LinearMap.sum_apply,LinearMap.smul_apply]
      simp only [zsmul_eq_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring

lemma pure_half : Pure (half F A) := by
  refine ⟨fun _ => ⟨⟨0,0,fun i j => F (A (axis i)) (A (axis j))/2⟩,fun x => ?_⟩,?_,?_⟩
  · change _ = F (A x) (A x) / 2
    rw [expand F A x x]
    simp only [Quad.eval,Pi.zero_apply,zero_mul,sum_const_zero,zero_add,sum_div]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · ext i
    simp [half]
  intro x
  ext i
  simp [half]

def diagInt (C : Fin n → Pt n) (x : Pt n) := ∑ i, ∑ j, C i j*x i*x j

lemma diag_mod (C : Fin n → Pt n) {x y : Pt n} (h : Matches q x y) :
    (q:ℤ) ∣ diagInt C x - diagInt C y := by
  simp only [diagInt,← sum_sub_distrib]
  refine dvd_sum fun i _ => dvd_sum fun j _ => ?_
  rw [show C i j*x i*x j - C i j*y i*y j =
    C i j*(x i-y i)*x j + C i j*y i*(x j-y j) by ring]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h i) _) _)
    (dvd_mul_of_dvd_right (h j) _)

lemma rational_half (hq : 0 < q) (hb : (q:ℝ) ≤ exp L)
    (h : ∀ x y, ∃ k : ℤ, (q:ℝ) * F (A x) (A y) = k) :
    RationalAt (L+1) (half F A) := by
  choose C hc using (fun i j => h (axis i) (axis j))
  have hq' : (q:ℝ) ≠ 0 := by positivity
  refine ⟨q*2,by omega,?_,fun x _ => diagInt C x,fun x => funext fun _ => ?_,
    fun _ _ _ e _ => diag_mod C e⟩
  · rw [Nat.cast_mul,Nat.cast_ofNat,exp_add]
    exact mul_le_mul hb (by linarith only [add_one_le_exp 1]) (by norm_num) (exp_pos _).le
  change F (A x) (A x) / 2 = _
  rw [expand F A x x]
  simp only [DQ.frac,diagInt,Int.cast_sum,Int.cast_mul,← hc,Nat.cast_mul,Nat.cast_ofNat,
    sum_div]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  field_simp

end Bi

end DD
end FourTerm
