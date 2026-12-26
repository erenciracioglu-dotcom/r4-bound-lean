module

public import FourTermBound.DVHessian
public import FourTermBound.DVRotation

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DK
variable {M : ℕ} {R η : ℝ} {I : Box} {Q : Quad I.n} {i : Fin I.n}

theorem large_corr (hM : 0 < M) (hR : 0 < R) (hη : 0 < η)
    (hh : 4/R ≤ η) (h : 200/R ≤ (η/2)^2) (hb : η ≤ bias I Q)
    (hm : (M:ℝ)*R ≤ I.H i) :
    200/R ≤ avg (range M) (fun a => avg (range M) (fun b => correlation I Q i a b)) := by
  let F := fun x => wave (Q.eval x)
  let z := cavg I.sites F
  let w := cavg I.sites (fun x => cavg (range M) (fshift Q i x))
  have hp : (range M).Nonempty := ⟨0,mem_range.mpr hM⟩
  have hi : (0:ℝ) < I.H i := by exact_mod_cast I.pos i
  have he : ‖w-z‖ ≤ η/2 := by
    unfold w
    rw [cavg.comm,← cavg.const hp z]
    refine cavg.dist hp fun a ha => ?_
    apply le_trans (I.move_shift i a F (fun x => (wave.norm _).le))
    apply le_trans _ (show 2/R ≤ η/2 by rw [show 2/R = (4/R)/2 by ring]; gcongr)
    rw [div_le_div_iff₀ hi hR]
    have h₁ : (a:ℝ) ≤ M := by exact_mod_cast (mem_range.mp ha).le
    linarith only [hm,mul_le_mul_of_nonneg_right h₁ hR.le]
  have hw : η/2 ≤ ‖w‖ := by
    change η ≤ ‖z‖ at hb
    linarith only [hb,(abs_le.mp (abs_norm_sub_norm_le w z)).1,he]
  exact h.trans ((pow_le_pow_left₀ (by positivity) hw 2).trans
    (corr_bound (range M) I.sites I.present (fshift Q i)))

lemma many_terms (hM : 0 < M) (hR : 0 < R) {f : ℕ → ℝ} (hf : ∀ a, f a ≤ 1)
    (ha : 100/R + 1/R < avg (range M) f) :
    100*(M:ℝ) ≤ R*((range M).filter fun a => 1/R ≤ f a).card := by
  have ht : (range M).Nonempty := ⟨0,mem_range.mpr hM⟩
  have h : avg (range M) f ≤ avg (range M)
      (fun a => (if 1/R ≤ f a then (1:ℝ) else 0) + 1/R) := by
    apply avg.mono
    intro a _
    split
    · exact (hf a).trans (le_add_of_nonneg_right (by positivity))
    next h => simpa using (not_le.mp h).le
  rw [avg.add,avg.const ht] at h
  have he := lt_of_lt_of_le ha h
  rw [add_lt_add_iff_right,avg,← sum_filter,sum_const,nsmul_eq_mul,mul_one,card_range,
    div_lt_div_iff₀ hR (by positivity),mul_comm _ R] at he
  exact he.le

theorem hess_many (hM : 0 < M) (hR : 0 < R)
    (ha : 200/R ≤ avg (range M) (fun a => avg (range M) (fun b => correlation I Q i a b)))
    (j : Fin I.n) :
    ∃ (S : Finset ℕ) (τ : ℝ), S ⊆ range M ∧ 100*(M:ℝ) ≤ R*S.card ∧
      ∀ a ∈ S, |residual ((a:ℝ)*hessian Q i j + τ)| ≤ R / I.H j := by
  rw [avg.commute] at ha
  have hr : 100/R+1/R < 200/R := by
    rw [← add_div,div_lt_div_iff_of_pos_right hR]
    norm_num
  obtain ⟨b,_,hb⟩ := avg.select (hr.trans_le ha) ⟨0,mem_range.mpr hM⟩
  let f := fun a => correlation I Q i a b
  refine ⟨(range M).filter (fun a => 1/R ≤ f a),-(b*hessian Q i j),
    filter_subset _ _,many_terms hM hR (fun a => corr_small I Q i a b) hb,?_⟩
  intro a h
  have hf := (mem_filter.mp h).2
  rw [← sub_eq_add_neg,← sub_mul]
  have he := (mul_le_mul_of_nonneg_right hf (abs_nonneg _)).trans (corr_geo I Q i j a b)
  rw [one_div,← div_eq_inv_mul,div_le_iff₀ hR,div_mul_eq_mul_div,one_mul] at he
  exact he

end DK
end FourTerm
