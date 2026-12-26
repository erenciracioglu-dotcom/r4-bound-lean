module

public import FourTermBound.DVLocalUnit
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing
namespace CY
open DQ
variable {j s n a d k m p e q : ℕ} {D : System j s n a d k} {W : Inverse D}

open Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem full_mod (hp : p.Prime) (M : Matrix ι ι ℤ)
    (h : ∀ i j, (M i j : ZMod p) = if i = j then 1 else 0) : M.det ≠ 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let f := Int.castRingHom (ZMod p)
  have he : f.mapMatrix M = 1 := by
    ext i j
    rw [Matrix.one_apply]
    exact h i j
  intro ht
  have hd := f.map_det M
  rw [he,det_one,ht,map_zero] at hd
  exact zero_ne_one hd

theorem detector_det (hp : p.Prime) (A B u x : ι → Pt n) (hx : ∀ i, Matches p (u i) (x i))
    (hu : ∀ i, u i ∈ cube n p) (hi : Function.Injective u)
    (h : ∀ i t, (p:ℤ)^e ∣ A i t + x i t * B i t ∧ ¬ (p:ℤ)^e ∣ B i t) :
    (Matrix.of (fun i j => detector p (A i) (B i) (u j))).det ≠ 0 := by
  choose g a b H using fun i t => strip_factors hp (h i t).1 (h i t).2
  let M := Matrix.of (fun i j => detector p (a i) (b i) (u j))
  have hm : M.det ≠ 0 := by
    apply full_mod hp
    intro i j
    have hh := detector_orthogonal hp (hu i) (hu j) (a:=a i) (b:=b i)
      (fun t => (H i t).2.2.2.2) (fun t => by
        have ht := dvd_add (H i t).2.2.2.1 (dvd_mul_of_dvd_left (hx i t) (b i t))
        rwa [sub_mul,← add_sub_assoc,add_right_comm,add_sub_cancel_right] at ht)
    simpa only [M,of_apply,hi.eq_iff] using hh
  let w (i : ι) := ∏ t, (g i t)^(p-1)
  have he : Matrix.of (fun i j => detector p (A i) (B i) (u j)) = diagonal w * M := by
    ext i j
    rw [of_apply,diagonal_mul,show A i = fun t => g i t * a i t from funext fun t =>
      (H i t).2.1,show B i = fun t => g i t * b i t from funext fun t => (H i t).2.2.1]
    exact detector_scale _ _ _ _ _
  rw [he,det_mul,det_diagonal]
  exact mul_ne_zero (prod_ne_zero_iff.mpr fun i _ =>
    prod_ne_zero_iff.mpr fun t _ => pow_ne_zero _ (H i t).1) hm

end CY
end FourTerm
