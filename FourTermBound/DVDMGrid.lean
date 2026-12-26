module

public import FourTermBound.DVDMFold

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DM
open Grid Local Fourier
variable {I : Box} {d n : ℕ} {U : Fiber I d} {b : ℝ}

lemma product_diff {a b c d : ℝ} (hc : 0 ≤ c ∧ c ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) :
    |a*b - c*d| ≤ |a-c| + |b-d| := by
  rw [show a*b-c*d = (a-c)*b + c*(b-d) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hb.1,abs_of_nonneg hc.1]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hb.2)
    (mul_le_of_le_one_left (abs_nonneg _) hc.2)

structure Prices (d n : ℕ) (v L b : ℝ) : Prop where
  hv : 0 < v
  small : v ≤ 1/100
  dim : (d:ℝ)+n ≤ b
  large : 1 ≤ L
  price : L/v + L*4 ≤ exp b

variable {v L : ℝ} {F : Vec d → ℝ} {G : Vec n → ℝ}

lemma Window.smooth (h : Window F L) (hp : Prices d n v L b) (c : Vec d) :
    Smooth (fun x => F (read v c x)) b := by
  refine ⟨(le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hp.dim,fun _ => h.cap _,
    fun _ _ hxy => congrArg F (read_period c hxy),?_⟩
  intro x y r hr hxy
  have hl : L/v ≤ exp b := by linarith only [hp.price,hp.large]
  exact (h.physical hp.hv hp.small hp.large c x y r hr hxy).trans
    (mul_le_mul_of_nonneg_right hl hr)

def joint (v : ℝ) (c : Vec d) (F : Vec d → ℝ) (G : Vec n → ℝ) (x : Vec (d+n)) :=
  F (read v c fun i => x (Fin.castAdd n i)) * G (folded fun j => x (Fin.natAdd d j))

lemma joint_at (v : ℝ) (c : Vec d) (F : Vec d → ℝ) (G : Vec n → ℝ) (x : Vec d) (y : Vec n) :
    joint v c F G (Fin.append x y) = F (read v c x) * G (folded y) := by
  simp only [joint,Fin.append_left,Fin.append_right]

lemma joint_smooth (h : Window F L) (hp : Prices d n v L b) (c : Vec d)
    (hg : ∀ x, 0 ≤ G x ∧ G x ≤ 1) (hl : Lip G L) :
    Smooth (joint v c F G) b := by
  refine ⟨by rw [Nat.cast_add];exact hp.dim,?_,?_,?_⟩
  · intro x
    exact ⟨mul_nonneg (h.cap _).1 (hg _).1,
      (mul_le_of_le_one_right (h.cap _).1 (hg _).2).trans (h.cap _).2⟩
  · intro x y he
    unfold joint
    have h₁ := read_period (v:=v) c (x:=fun i => x (Fin.castAdd n i))
      (y:=fun i => y (Fin.castAdd n i)) (fun i => he _)
    have h₂ := folded_period (x:=fun j : Fin n => x (Fin.natAdd d j))
      (y:=fun j => y (Fin.natAdd d j)) (fun j => he _)
    rw [h₁,h₂]
  · intro x y r hr he
    apply (product_diff (h.cap _) (hg _)).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right hp.price hr)
    rw [add_mul,mul_assoc L 4]
    exact add_le_add (h.physical hp.hv hp.small hp.large c _ _ _ hr (fun i => he _))
      (hl _ _ _ (by positivity) (folded_near (fun i => he _)))

end DM
end FourTerm
