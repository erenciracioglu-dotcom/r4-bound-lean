module

public import FourTermBound.DVDDVolume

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

variable {F : Bi (Twin m d)} {A : Line m d} {q' : ℕ}

open Matrix
namespace Volume
variable {W : Fin (m+d) → Twin m d} {v : Twin m d} {i j : Fin (m+d)}
  {ω : Vec (m+d)}

def extra (A : Line m d) : Matrix (Fin (m+d)) (Fin (m+d)) ℝ :=
  Matrix.of (Fin.append (fun i => pack ((0:Vec m),A (axis i))) (fun _ => 0))

lemma extra_start (A : Line m d) (i : Fin m) :
    extra A (Fin.castAdd d i) = pack ((0:Vec m),A (axis i)) :=
  by ext; simp [extra]

lemma extra_end (A : Line m d) (i : Fin d) :
    extra A (Fin.natAdd m i) = 0 := by ext; simp [extra]

lemma extra_zero (A : Line m d) (h : j ≤ i) : extra A i j = 0 := by
  cases i using Fin.addCases with
  | right i => rw [extra_end]; rfl
  | left i =>
    rw [extra_start]
    cases j using Fin.addCases with
    | left j => rw [left]; rfl
    | right j =>
      have hh := Fin.le_iff_val_le_val.mp h
      simp only [Fin.val_natAdd,Fin.val_castAdd] at hh
      omega

lemma shear_det (A : Line m d) : (1-extra A).det = 1 := by
  have hu : (1-extra A).IsUpperTriangular := by
    intro i j h
    change j < i at h
    rw [Matrix.sub_apply,extra_zero A (le_of_lt h),Matrix.one_apply_ne (ne_of_gt h),sub_zero]
  rw [det_of_isUpperTriangular hu]
  exact prod_eq_one fun i _ => by rw [Matrix.sub_apply,extra_zero A le_rfl,one_apply_eq,sub_zero]

def shear (A : Line m d) (v : Twin m d) : Twin m d := (v.1,v.2 - extend A v.1)

lemma preserve (W : Fin (m+d) → Twin m d) (A : Line m d) :
    vol (shear A ∘ W) = vol W := by
  have he : rows (shear A ∘ W) = rows W * (1-extra A) := by
    rw [Matrix.mul_sub,Matrix.mul_one]
    ext i j
    rw [row_at,Function.comp_apply,Matrix.sub_apply,Matrix.mul_apply,Fin.sum_univ_add]
    cases j using Fin.addCases with
    | left j =>
      simp only [extra_start,extra_end,row_at,left,Pi.zero_apply,mul_zero,sum_const_zero,
        zero_add,sub_zero,shear]
    | right j =>
      simp only [extra_start,extra_end,row_at,left,right,Pi.zero_apply,mul_zero,sum_const_zero,
        add_zero,shear,Pi.sub_apply,extend,LinearMap.coe_mk,AddHom.coe_mk,
        Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [vol,he,det_mul,shear_det,mul_one,vol]

end Volume

end DD
end FourTerm
