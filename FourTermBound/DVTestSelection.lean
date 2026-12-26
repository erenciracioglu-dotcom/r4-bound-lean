module

public import FourTermBound.DVTestBasis
public import FourTermBound.DVFinite

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DI.Cover
variable {d k n : ℕ} {R b r : ℝ} {F : Test d k}

variable {G : Law d k} {x y z : Point d k}

variable (hR : 100 ≤ R)

variable {α : Type} {s : Finset α} {a : α → ℝ} {g : α → Point d k}

include hR
lemma total_error {N : ℕ} (hN : (N:ℝ) ≤ exp (R^4)) :
    N * exp (-(R^5)) + 4*error R < exp (-R) := by
  have hp := mul_le_mul_of_nonneg_right hR (show 0 ≤ R^4 by positivity)
  have hs : R ≤ R^4 := le_self_pow₀ (by linarith only [hR]) (by decide)
  have hf : (N:ℝ)*exp (-(R^5)) ≤ error R := by
    apply (mul_le_mul_of_nonneg_right hN (exp_pos _).le).trans
    rw [← exp_add,error,exp_le_exp]
    linarith only [hp,hs,hR]
  have he : 5*error R < exp (-R) := by
    apply lt_of_lt_of_le (mul_lt_mul_of_pos_right
      (show 5 < exp R by linarith only [add_one_le_exp R,hR]) (exp_pos _))
    rw [← exp_add,exp_le_exp]
    linarith only [hR]
  linarith only [hf,he]

lemma sum_control (hf : Data F R) (hs : s.Nonempty) (ha : ∀ i ∈ s, |a i| ≤ 2)
    (g : α → Point d k) :
    avg s (fun i => a i * F.read (g i)) ≤
      (∑ z ∈ centers d k R, F.read z * avg s (fun i => a i * basis F.G R z (g i))) +
        4*error R := by
  let f := fun z i => F.read z * (a i * basis F.G R z (g i))
  have he : avg s (fun i => a i * F.read (g i)) ≤
      avg s (fun i => (∑ z ∈ centers d k R, f z i) + 4*error R) := by
    apply avg.mono
    intro i hi
    have hu := abs_le.mp (show |a i * (F.read (g i) -
        ∑ z ∈ centers d k R, F.read z * basis F.G R z (g i))| ≤ 2*(2*error R) by
      rw [abs_mul]
      exact mul_le_mul (ha i hi) (approximate hR hf _) (abs_nonneg _) (by norm_num))
    have hh : (∑ z ∈ centers d k R, f z i) =
        a i * ∑ z ∈ centers d k R, F.read z * basis F.G R z (g i) := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    rw [hh]
    linarith only [hu.2]
  rw [avg.add,avg.const hs,← avg.commute_sum] at he
  simpa only [f,avg.mul] using he

theorem select (hf : Data F R) (hs : s.Nonempty) (ha : ∀ i ∈ s, |a i| ≤ 2)
    (hg : exp (-R) ≤ avg s (fun i => a i * F.read (g i))) :
    ∃ z : ↥(centers d k R),
      exp (-(R^5)) ≤ avg s (fun i => a i * (normalized F.G hR z).read (g i)) := by
  by_contra! h
  have ht := hg.trans (sum_control hR hf hs ha g)
  apply (total_error hR (card_centers hR hf.horiz hf.central)).not_ge
  apply ht.trans
  apply add_le_add_left
  have he : ((centers d k R).card:ℝ)*exp (-(R^5)) =
      ∑ _z ∈ centers d k R, exp (-(R^5)) := by rw [sum_const,nsmul_eq_mul]
  rw [he]
  apply sum_le_sum
  intro z hz
  apply (mul_le_mul_of_nonneg_left (h ⟨z,hz⟩).le (F.read_cap z).1).trans
  exact mul_le_of_le_one_left (exp_pos _).le (F.read_cap z).2

end DI.Cover
end FourTerm
