module

public import FourTermBound.DVPeriodizeMode
public import FourTermBound.DVDirectLaw
public import FourTermBound.DVCharacterLaw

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

open ScalarPartner
variable {F : Test d k} {H : Test f 1} {v : Pt 1} {V : Vec f → ℂ}

def product (T : Vec d → ℂ) (V : Vec f → ℂ) (x : Vec (d+f)) :=
  T (pair x).1 * V (pair x).2

lemma cov (ht : DJ.Mode F b u T) : Covariant (projectedLaw F.G u) T := by
  intro x p
  rw [projected_cross]
  exact ht.law x p

lemma cov_product (ht : Covariant G T) (hv : Covariant W V) :
    Covariant (direct G W) (product T V) := by
  intro x p
  have ha := ht (pair x).1 (read (first d f) p)
  have hb := hv (pair x).2 (read (second d f) p)
  change T (pair (x+asReal p)).1 = T (pair x).1 * wave (-(G.cross (pair x).1
    (pair (asReal p)).1 0)) at ha
  change V (pair (x+asReal p)).2 = V (pair x).2 * wave (-(W.cross (pair x).2
    (pair (asReal p)).2 0)) at hb
  rw [product,ha,hb,product,direct_cross,neg_add,wave.add]
  ring

lemma local_product (ht : DJ.Mode F b u T) (hv : DJ.Mode H L v V) :
    LocalBound (product T V) (exp b + exp L) := by
  refine ⟨by positivity,fun x => ?_,?_⟩
  · rw [product,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hv.cap _)).trans (ht.cap _)
  intro x y t hn hx hy h
  have ha : ‖(T (pair x).1-T (pair y).1)*V (pair x).2‖ ≤ exp b*t := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hv.cap _)).trans
      (ht.lip _ _ _ hn (fun i => hx (first d f i)) (fun i => hy (first d f i))
        (fun i => h (first d f i)))
  have hc : ‖T (pair y).1*(V (pair x).2-V (pair y).2)‖ ≤ exp L*t := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ht.cap _)).trans
      (hv.lip _ _ _ hn (fun i => hx (second d f i)) (fun i => hy (second d f i))
        (fun i => h (second d f i)))
  rw [add_mul]
  convert (norm_add_le _ _).trans (add_le_add ha hc) using 2
  simp only [product,sub_mul,mul_sub]
  abel

end Split

end DD
end FourTerm
