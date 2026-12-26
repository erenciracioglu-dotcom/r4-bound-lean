module

public import FourTermBound.DVFiberCompare

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace FiberSum
open Matrix
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β]
  {A : Matrix α α ℤ} {B : Matrix α β ℤ} {z : α → ℤ} {x : β → ℤ}

variable {E : α → ℝ} {D : β → ℝ} {Y a δ : ℝ} {w : α → ℤ}
  {f : α → ℝ → ℝ} {g : β → ℝ → ℝ}

def scaled (D : β → ℝ) (x : β → ℤ) (i : β) := (x i:ℝ)/D i
def target (Y : ℝ) (z : α → ℤ) (i : α) := (z i:ℝ)/Y
def rescale (B : Matrix α β ℤ) (D : β → ℝ) (Y : ℝ) : Matrix α β ℝ :=
  Matrix.of fun i j => (B i j:ℝ) * D j / Y

lemma rescale_det (A : Matrix α α ℤ) (E : α → ℝ) (Y : ℝ) :
    (rescale A E Y).det = (A.det:ℝ) * (∏ i, E i) / Y^Fintype.card α := by
  let A' : Matrix α α ℝ := A.map fun n => (n:ℝ)
  have h : rescale A E Y = Y⁻¹ • Matrix.of (fun i j => E j * A' i j) := by
    ext i j
    simp [rescale,A',div_eq_mul_inv,mul_comm]
  rw [h,det_smul,det_mul_row,inv_pow,Int.cast_det]
  unfold A'
  ring

omit [Fintype α] [DecidableEq α] in
lemma rescale_vec (B : Matrix α β ℤ) (Y : ℝ) (x : β → ℤ) (hD : ∀ j, 0 < D j) :
    (rescale B D Y).mulVec (scaled D x) = target Y (B.mulVec x) := by
  funext i
  simp only [mulVec,dotProduct,rescale,scaled,target,of_apply,Int.cast_sum,Int.cast_mul,div_eq_mul_inv,Finset.sum_mul]
  apply sum_congr rfl
  intro j _
  have hd := (hD j).ne'
  rw [show (B i j:ℝ)*D j*Y⁻¹*((x j:ℝ)*(D j)⁻¹) =
    (B i j:ℝ)*(x j:ℝ)*Y⁻¹*(D j*(D j)⁻¹) by ring,mul_inv_cancel₀ hd,mul_one]

def solve (M : Matrix α α ℝ) (N : Matrix α β ℝ) (y : α → ℝ) (t : β → ℝ) :=
  M⁻¹.mulVec (y-N.mulVec t)

lemma to_solution (hA : A.det ≠ 0) (hE : ∀ i, 0 < E i) (hD : ∀ j, 0 < D j)
    (hY : 0 < Y) (hz : A.mulVec w+B.mulVec x=z) :
    solve (rescale A E Y) (rescale B D Y) (target Y z) (scaled D x) = scaled E w := by
  have hm : IsUnit (rescale A E Y).det := by
    rw [rescale_det,isUnit_iff_ne_zero]
    exact div_ne_zero (mul_ne_zero (by exact_mod_cast hA)
      (prod_pos (fun i _ => hE i)).ne') (pow_ne_zero _ hY.ne')
  have ht : target Y z = target Y (A.mulVec w) + target Y (B.mulVec x) := by
    funext i
    simp [← hz,target,add_div]
  rw [solve,ht,rescale_vec B Y x hD,add_sub_cancel_right,← rescale_vec A Y w hE,
    mulVec_mulVec,nonsing_inv_mul _ hm,one_mulVec]

end FiberSum
end FourTerm
