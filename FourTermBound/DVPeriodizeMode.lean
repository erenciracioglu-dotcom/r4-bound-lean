module

public import FourTermBound.DVCompactAmplitude
public import FourTermBound.DVWave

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

def Covariant (G : Law d 1) (T : Vec d → ℂ) :=
  ∀ (x : Vec d) (p : Pt d),
    T (x+asReal p) = T x * wave (-(G.cross x (asReal p) 0))

def reading (φ : Vec d → ℂ) (G : Law d 1) (x : Vec d) (z : ℝ) :=
  ∑ p ∈ lifts x, φ (x-asReal p) * wave (z-G.cross x (asReal p) 0)

lemma Covariant.at_lift (h : Covariant G T) (x : Vec d) (p : Pt d) :
    T (x-asReal p)*wave (-(G.cross x (asReal p) 0)) = T x := by
  have he := h (x-asReal p) p
  have ha : G.cross (x-asReal p) (asReal p) 0 = G.cross x (asReal p) 0 := by
    simp only [Law.cross,Pi.sub_apply,mul_sub,sub_mul,sum_sub_distrib]
    rw [G.alternating,sub_zero]
  rw [sub_add_cancel,ha] at he
  exact he.symm

theorem Covariant.exact_sum (h : Covariant G T) (x : Vec d) (z : ℝ) :
    reading (cut T) G x z = T x * wave z := by
  have hu : (∑ p ∈ lifts x, (shape 1 (x-asReal p):ℂ)) = 1 := by
    rw [← Complex.ofReal_sum,unity,Complex.ofReal_one]
  calc
    _ = ∑ p ∈ lifts x, (shape 1 (x-asReal p):ℂ)*(T x * wave z) := by
      apply sum_congr rfl
      intro p _
      rw [cut,sub_eq_add_neg z,add_comm z,wave.add,← mul_assoc, mul_assoc
        (shape 1 (x-asReal p):ℂ) (T (x-asReal p)),h.at_lift,mul_assoc]
    _ = _ := by rw [← sum_mul,hu,one_mul]

end DD
end FourTerm
