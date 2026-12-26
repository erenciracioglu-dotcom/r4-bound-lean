module

public import FourTermBound.DVCZKernel
public import FourTermBound.DVCZLaw
public import FourTermBound.DVDCPairTests

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace CZ
open ShiftRoth Grid
set_option exponentiation.threshold 4096
variable {G : Type} [Fintype G] [AddCommGroup G]
variable {Γ Λ : Finset (CharG G)} {a L b r u w K p : ℝ}
variable {A C U P : Finset G} {m n : ℕ}

variable {x y : G} {z v : Vec m}

variable {η R η' : ℝ} {f : G → ℝ}

def volume (Γ : Finset (CharG G)) (K w : ℝ) := ∑ x, kernel Γ K w x

lemma volume_pos (Γ : Finset (CharG G)) (K w : ℝ) : 0 < volume Γ K w :=
  sum_pos (fun _ _ => exp_pos _) univ_nonempty

def sample (Γ : Finset (CharG G)) (K w : ℝ) : Law G where
  prob x := kernel Γ K w x / volume Γ K w
  nn x := div_nonneg (exp_pos _).le (volume_pos _ _ _).le
  total := by rw [← sum_div]; exact div_self (volume_pos _ _ _).ne'

lemma on_ball (hk : x ∈ ball Γ w) (hw : 0 ≤ w) (K : ℝ) :
    kernel Γ K w x = 1 := by
  have he := (dist_mem hw).mpr hk
  simp only [kernel,flat,max_eq_right (sub_nonpos.mpr he),mul_zero,exp_zero]

lemma volume_core (Γ : Finset (CharG G)) (K : ℝ) (hw : 0 ≤ w) :
    size (ball Γ w) ≤ volume Γ K w := by
  have he : size (ball Γ w) = ∑ x ∈ ball Γ w, kernel Γ K w x := by
    rw [← mul_one (size _),← sum_size_mul]
    exact sum_congr rfl fun _ hx => (on_ball hx hw K).symm
  rw [he]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => (exp_pos _).le)

lemma sample_atom (hk : 0 ≤ K) (w : ℝ) (Γ : Finset (CharG G)) (x : G) :
    (sample Γ K w).prob x ≤ 1/volume Γ K w :=
  div_le_div_of_nonneg_right (flat_cap hk _ _) (volume_pos _ _ _).le

lemma sample_bad (hk : 0 ≤ K) (hr : 0 ≤ r) (hx : x ∉ ball Γ r) (w : ℝ) :
    (sample Γ K w).prob x ≤ exp (-K*(r-w)) / volume Γ K w := by
  have hv := le_of_not_ge (mt (dist_mem hr).mp hx)
  apply div_le_div_of_nonneg_right _ (volume_pos _ _ _).le
  exact exp_monotone (mul_le_mul_of_nonpos_left
    ((sub_le_sub hv le_rfl).trans (le_max_left _ _)) (neg_nonpos.mpr hk))

lemma dist_change (Γ : Finset (CharG G)) (x y : G) :
    |dist Γ (x+y)-dist Γ x| ≤ dist Γ y := by
  have he := dist_add Γ (x+y) (-y)
  rw [add_neg_cancel_right,dist_neg] at he
  exact abs_le.mpr ⟨by linarith only [he],by linarith only [dist_add Γ x y]⟩

lemma sample_change (hk : 0 ≤ K) (hr : 0 ≤ r) (hy : y ∈ ball Γ r)
    (hc : K*r ≤ η) (x : G) (w : ℝ) :
    (sample Γ K w).prob (x+y) ≤ exp η * (sample Γ K w).prob x := by
  change _ / volume Γ K w ≤ _ * (_ / volume Γ K w)
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (volume_pos _ _ _).le
  have h := (abs_le.mp (flat_log hk w (dist Γ (x+y)) (dist Γ x))).2
  have hh := h.trans ((mul_le_mul_of_nonneg_left
    ((dist_change Γ x y).trans ((dist_mem hr).mpr hy)) hk).trans hc)
  simpa only [kernel,exp_add,exp_log (show 0 < flat K w (dist Γ x) from exp_pos _),
    exp_log (show 0 < flat K w (dist Γ (x+y)) from exp_pos _)] using
    exp_monotone (sub_le_iff_le_add.mp hh)

end CZ
end FourTerm
