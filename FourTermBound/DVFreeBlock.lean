module

public import FourTermBound.DVSampler

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DN
variable {p d C : ℕ} {w t c δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

variable {n a l m : ℕ} {b : ℝ}

open DT

variable {A : Chart p w U}

def width (p : ℕ) := freeCols p / 2

lemma free_bounds (call : Call p C δ w t I f U) :
    rank p ≤ width p ∧ I.n + 2*p^2+4 ≤ width p ∧ d+rank p+2*p^2+4 ≤ width p := by
  have hh := call.forecast.free
  unfold width
  omega

lemma modulus_room (call : Call p C δ w t I f U) :
    2 ≤ modulusLimit (budget p w) ∧
    exp ((p:ℝ)^2) ≤ (modulusLimit (budget p w):ℝ) := by
  have hb := call.forecast.large
  have hw := budget_ge p w
  have h : 1 ≤ budget p w := by linarith only [hb,hw]
  have hl := call.late.lower
  constructor
  · have hz : (2:ℝ) ≤ modulusLimit (budget p w) :=
      le_trans (by linarith only [one_le_pow₀ h (n:=60000),
        add_one_le_exp (budget p w^60000)]) hl
    exact_mod_cast hz
  exact (exp_monotone ((p_square hb).trans
    ((pow_le_pow_left₀ (by linarith only [hb]) hw _).trans
      (pow_le_pow_right₀ h (by decide))))).trans hl

namespace Chart
variable (A : Chart p w U)

def free (i : Fin (freeCols p)) : Fin A.longs :=
  Fin.natAdd (I.n+32) (Fin.castAdd (2*A.a*realPairs p) i)

def near (h : rank p ≤ width p) (i : Fin (rank p)) :=
  A.free ⟨i.val,by unfold width at h;omega⟩

def far (i : Fin (width p)) :=
  A.free ⟨width p+i.val,by have := i.isLt;unfold width at *;omega⟩

lemma near_index (h : rank p ≤ width p) (i : Fin (rank p)) :
    (A.near h i).val = I.n+32+i.val := rfl

lemma far_index (i : Fin (width p)) :
    (A.far i).val = I.n+32+(width p+i.val) := rfl

lemma separated (h : rank p ≤ width p) (i : Fin (rank p)) (j : Fin (width p)) :
    (A.near h i).val < (A.far j).val := by
  rw [A.near_index,A.far_index]
  omega

end Chart
end DN
end FourTerm
