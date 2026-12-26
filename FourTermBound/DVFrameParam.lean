module

public import FourTermBound.DVLowAction
public import FourTermBound.DVSlowAt

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DI.Sample DN DN.Menu DN.Parts DQ
namespace DH
variable {I J : Box} {m n d k q M N D : ℕ} {b H r c : ℝ}
    {F : Test d k} {A : DI.Item} {P : DI.Sample.Path n m} {S : Progressions m}
    {U : Fin I.n → ℕ} {w : Pt n → ℝ}

variable {f l p : ℕ} {L B : ℝ} {S₀ : DK.Frame k}
    {G : Law d k} {W : Law f k}



open Signal.Selection
variable {K₀ : Vec d →ₗ[ℝ] Vec d} {T : Vec f →ₗ[ℝ] Vec d} {M₀ : DK.Frame f}
  {P : DI.Sample.Path n J.n} {g₀ : Orbit J.n d k} {H₀ : AddSubgroup (Vec k)}


open DK
namespace Axes
variable (S : Frame d) {x y : Vec d}

lemma read_inverse (x : Vec d) : rowsMap S (inverse S x) = x :=
  funext fun i => solves S x i

lemma injective : Function.Injective (rowsMap S) := by
  intro x y he
  ext i
  have a := cramer_row S.M (axis i) x
  have b := cramer_row S.M (axis i) y
  have ht (j) : rowValue (S.M j) x = rowValue (S.M j) y := congrFun he j
  simp_rw [ht] at a
  have h := a.symm.trans b
  have hd : (S.M.det:ℝ) ≠ 0 := by exact_mod_cast S.det
  simpa [rowValue,axis,Pi.single_apply] using mul_left_cancel₀ hd h

lemma cancel (x : Vec d) : inverse S (rowsMap S x) = x :=
  injective S (read_inverse S _)

def free : Vec d →ₗ[ℝ] Vec d where
  toFun x i := if i ∈ S.free then x i else 0
  map_add' x y := by ext i; simp only [Pi.add_apply]; split <;> simp
  map_smul' r x := by ext i; simp only [Pi.smul_apply,smul_eq_mul]; split <;> simp

def kernel : Vec d →ₗ[ℝ] Vec d :=
  (denominator S:ℝ) • (inverse S).comp (free S)

def extract : Vec d →ₗ[ℝ] Vec d :=
  (denominator S:ℝ)⁻¹ • rowsMap S

lemma free_at (u : Vec d) (i : Fin d) :
    free S u i = if i ∈ S.free then u i else 0 := rfl

lemma inside (u : Vec d) : S.space.mem (kernel S u) := by
  apply (S.mem _).mpr
  intro i hi
  change rowsMap S (kernel S u) i = 0
  simp only [kernel,LinearMap.smul_apply,LinearMap.comp_apply,map_smul,read_inverse,
    Pi.smul_apply,smul_eq_mul,free_at,ite_eq_right hi,mul_zero]

lemma restore (h : S.space.mem x) : kernel S (extract S x) = x := by
  have he : free S (rowsMap S x) = rowsMap S x := by
    ext i
    rw [free_at]
    split
    · rfl
    next hi => exact ((S.mem x).mp h i hi).symm
  have hp := denominator_pos S
  simp only [kernel,extract,LinearMap.smul_apply,LinearMap.comp_apply,map_smul,he,cancel]
  exact inv_smul_smul₀ (by positivity : (denominator S:ℝ) ≠ 0) x

end Axes

end DH
end FourTerm
