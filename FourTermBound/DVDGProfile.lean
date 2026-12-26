module

public import FourTermBound.DVProductBudget
public import FourTermBound.DVDDArray

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing DD DH
open scoped ComplexConjugate
namespace DG.Profile
variable {n d k : ℕ} {b L r : ℝ} {G : Law d 1} {F : Test d k} {T : Vec d → ℂ}
  {a x y : Vec d} {u : Pt k} {g : Orbit n d k}

def kernel (G : Law d 1) (T : Vec d → ℂ) (a x : Vec d) :=
  T (x+a) * conj (T x) * wave (skew G a x)

lemma cap (ht : ∀ x, ‖T x‖ ≤ 1) (G : Law d 1) (a x : Vec d) :
    ‖kernel G T a x‖ ≤ 1 := by
  rw [kernel,norm_mul,wave.norm,mul_one,norm_mul,RCLike.norm_conj]
  exact (mul_le_of_le_one_left (norm_nonneg _) (ht _)).trans (ht _)

lemma period (ht : Covariant G T) (a x : Vec d) (p : Pt d) :
    kernel G T a (x+asReal p) = kernel G T a x := by
  have h : -(skew G (x+a) (asReal p)) + -(-(skew G x (asReal p))) +
      skew G a (x+asReal p) = skew G a x := by
    rw [map_add,LinearMap.add_apply,map_add]
    ring
  rw [kernel,add_right_comm x,ht,ht,map_mul,← wave.neg,kernel]
  simp only [← skew_at]
  conv_rhs => rw [← h,wave.add,wave.add]
  ring

lemma derivative (ht : Covariant G T) (x a : Vec d) (p : Pt d) (z w : ℝ) :
    T (x+a+asReal p)*wave z * conj (T x*wave w) =
    kernel G T a x * wave (z-w-skew G (x+a) (asReal p)-skew G a x) := by
  have h : skew G a x + (z-w-skew G (x+a) (asReal p)-skew G a x) =
      -skew G (x+a) (asReal p) + (z-w) := by ring
  rw [ht,kernel,mul_assoc (T (x+a)*conj (T x)),← wave.add,h,wave.add,wave.sub,
    map_mul,skew_at]
  ring

end DG.Profile
end FourTerm
