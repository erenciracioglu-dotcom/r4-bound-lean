module

public import FourTermBound.DVSmallInverse

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DI.Sample
variable {I J : Box} {n m N : ℕ} {f : Pt I.n → ℝ} {a c b t : ℝ}

variable {ε : ℝ} {U : Fin I.n → ℕ} {V : Slopes I.n J.n} {P : Path I.n J.n}

variable {C D : ℕ} {z α β : ℝ} {A : Item}
open Cover


lemma cost_large (hd : 100 ≤ D) (t : ℝ) : 100 ≤ localCost D t := by
  have h : 100 ≤ (D:ℝ)*(2+complexity t) :=
    (show 100 ≤ (D:ℝ) by exact_mod_cast hd).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith only [complexity_lower t]))
  exact h.trans (le_self_pow₀ (by linarith only [h]) (by decide))

lemma cost_half (hz : 100 ≤ z) : exp (-z) ≤ (1/2)*exp (-(z/2)) := by
  rw [one_div,← div_eq_inv_mul,le_div_iff₀ (by norm_num)]
  apply (mul_le_mul_of_nonneg_left
    (show 2 ≤ exp (z/2) by linarith only [hz,add_one_le_exp (z/2)]) (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  linarith

def observed (J : Box) (g : Pt n → ℝ) (b : ℝ) (A : Item) (P : Path n J.n) :=
  scored A J.sites (g ∘ site P) (exp (-b))

lemma discount (hc : 0 < c) (hc' : c ≤ 1/16) (hf : Sparse I f)
    (hg : good I J f c P) (hz : 100 ≤ z)
    (hu : scored A J.sites (fun y => f (site P y) - (1+8*c)*value J f P)
      (exp (-(z/2)))) : observed J (weight I f c) z A P := by
  obtain ⟨g,hg'⟩ := hu
  have hp := avg.nonneg (f:=f) (s:=I.sites) fun x h => (hf.bounds x h).1
  have h := comparison hc hc' hp hg.1.2
  refine ⟨g,le_trans (cost_half hz) ?_⟩
  apply (mul_le_mul_of_nonneg_left hg' (by norm_num : (0:ℝ) ≤ 1/2)).trans
  rw [← avg.mul]
  apply avg.mono
  intro y hy
  simp only [Function.comp_apply,weight,onBox,ite_eq_left (hg.1.1 _ hy)]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [h]) (A.F.cap _ _).1

lemma good.test (hab : Absolute D c) (hd : 100 ≤ D) (hc : 0 < c) (hc' : c ≤ 1/16)
    (hs : Sides J N) (hw : ∀ j, D ≤ J.H j)
    (ht : 0 < t) (ht' : t ≤ 1) (hf : Sparse I f) (ha : t/2 ≤ avg I.sites f)
    (hg : good I J f c P) :
    ∃ A : Item, A.allowed D (localCost D t) t ∧ observed J (weight I f c) (localCost D t) A P := by
  obtain ⟨A,hA,hg'⟩ := hab J N hs hw t ht ht' _ (hg.sparse_input hf)
    (sample_density hc' ht ha hg.1.2)
  exact ⟨A,hA,discount hc hc' hf hg (cost_large hd t) hg'⟩

end DI.Sample
end FourTerm
