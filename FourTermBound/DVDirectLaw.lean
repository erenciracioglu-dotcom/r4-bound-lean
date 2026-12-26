module

public import FourTermBound.DVPartnerForm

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

open DH DH.Block
namespace Split
variable (G : Law d 1) (W : Law f 1)

def first (d f : ℕ) : Fin d ↪ Fin (d+f) where
  toFun := Fin.castAdd f
  inj' := by intro i j h; exact Fin.ext (congrArg (Fin.val : Fin (d+f) → ℕ) h)

def second (d f : ℕ) : Fin f ↪ Fin (d+f) where
  toFun := Fin.natAdd d
  inj' := by
    intro i j h
    apply Fin.ext
    exact Nat.add_left_cancel (congrArg Fin.val h)

def pair (x : Vec (d+f)) : Twin d f := (read (first d f) x,read (second d f) x)

lemma recover (x : Vec d) (y : Vec f) :
    pair (Fin.append x y) = (x,y) :=
  Prod.ext (funext fun i => Fin.append_left _ _ i) (funext fun i => Fin.append_right _ _ i)

def combined (j : Fin 1) := matrix (first d f) (G.Ω j) + matrix (second d f) (W.Ω j)

lemma value (x y : Vec (d+f)) (j : Fin 1) :
    ∑ i, ∑ t, ((combined G W j i t):ℝ)*x i*y t =
      G.cross (pair x).1 (pair y).1 j + W.cross (pair x).2 (pair y).2 j := by
  simp only [combined,Pi.add_apply,Int.cast_add,add_mul,sum_add_distrib]
  exact congrArg₂ (·+·) (matrix_sum (first d f) (G.Ω j) x y)
    (matrix_sum (second d f) (W.Ω j) x y)

def direct : Law (d+f) 1 where
  Ω := combined G W
  alternating x j := by
    rw [value]
    exact (congrArg₂ (·+·) (G.alternating (pair x).1 j)
      (W.alternating (pair x).2 j)).trans (zero_add _)

lemma direct_cross (x y : Vec (d+f)) (j : Fin 1) :
    (direct G W).cross x y j =
      G.cross (pair x).1 (pair y).1 j + W.cross (pair x).2 (pair y).2 j := value G W x y j

lemma direct_low (hg : LowLaw G L) (hw : LowLaw W L) :
    LowLaw (direct G W) (L+1) := by
  intro x y s t hs ht hx hy j
  rw [direct_cross]
  apply (abs_add_le _ _).trans
  have h₁ := lift_low (first d f) hg x y s t hs ht hx hy j
  have h₂ := lift_low (second d f) hw x y s t hs ht hx hy j
  rw [lift_cross] at h₁ h₂
  apply (add_le_add h₁ h₂).trans
  rw [exp_add]
  have he : 2 ≤ exp 1 := by linarith only [add_one_le_exp 1]
  linarith only [mul_le_mul_of_nonneg_right he
    (show 0 ≤ exp L*s*t by positivity)]

end Split

end DD
end FourTerm
