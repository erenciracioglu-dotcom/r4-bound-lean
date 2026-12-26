module

public import FourTermBound.DVDCInsert

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DC
open Grid
variable {n m d k : ℕ} {u v r B : ℝ} {G : Law d k} {F : Test d k} {g : Orbit n d k}

namespace Extra

variable {ψ : ℝ → ℝ} {V : Pt n → ℝ}

lemma product_loss {a b x y r s : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1)
    (hh : |a-b| ≤ r) (hu : |x-y| ≤ s) : |a*x-b*y| ≤ r+s := by
  rw [show a*x-b*y = (a-b)*y + a*(x-y) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg ha.1,abs_of_nonneg hy.1]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hy.2).trans hh)
    ((mul_le_of_le_one_left (abs_nonneg _) ha.2).trans hu)

lemma put_data (h : Unit ψ) (hf : Data F B) : Data (put F h) (B+2) := by
  have hu := hf.large
  have he : exp B + 2 ≤ exp (B+2) := by
    rw [exp_add]
    linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp 2) (exp_pos B).le,
      add_one_le_exp B,hu]
  refine ⟨by linarith only [hu],?_,by linarith only [hf.central],
    fun i j l => (coeff hf i j l).trans (by linarith only [he]),?_⟩
  · rw [Nat.cast_add,Nat.cast_one]
    linarith only [hf.horiz]
  intro x y z w r hr hx hy hz hw hp hq
  have ht := hf.lip (rest x) (rest y) z w r hr (fun i => hx i.succ)
    (fun i => hy i.succ) hz hw (fun i => hp i.succ) hq
  apply (product_loss (h.cap (x 0)) (F.cap _ w)
    (h.lip (x 0) (y 0)) ht).trans
  have hh : |x 0-y 0| ≤ r := hp 0
  linarith only [hh,mul_le_mul_of_nonneg_right he hr]

def place (g : Orbit n d k) (hV : Affine V) : Orbit n (d+1) k where
  X x := Fin.cons (V x) (g.X x)
  Z := g.Z
  aff j := by
    cases j using Fin.cases with
    | zero => exact hV
    | succ j => exact g.aff j
  quad := g.quad

lemma evaluate (g : Orbit n d k) (F : Test d k) (h : Unit ψ) (hV : Affine V) (x : Pt n) :
    (place g hV).test (put F h) x = ψ (V x) * g.test F x := rfl

end Extra

end DC
end FourTerm
