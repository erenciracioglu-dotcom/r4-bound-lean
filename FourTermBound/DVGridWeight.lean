module

public import FourTermBound.DVGridProduct

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


namespace Grid
variable {n d k M : ℕ} {g a : ℝ}

def discount (g : ℝ) (k d : ℕ) := g / (1+(k:ℝ)⁻¹)^d

lemma price (hk : 0 < k) (g : ℝ) (d : ℕ) :
    discount g k d * mass (k+1) d = g * mass k d := by
  have h : 0 < (1+(k:ℝ)⁻¹)^d := by positivity
  rw [ratio _ hk,discount]
  field_simp

lemma mass_pos (hk : 0 < k) (d : ℕ) : 0 < mass k d := by
  unfold mass
  positivity

lemma term_bound {b : Vec d} {v e f : ℝ} (F : Vec d → ℝ)
    (hk : 0 < k) (hm : 2*(k+1) ≤ M) (ha : a < 1)
    (hx : ∀ i, Int.fract (M*b i) < a) (hf : 0 ≤ f ∧ f ≤ 1)
    (hg : 0 ≤ g ∧ g ≤ 1) (he : 0 ≤ e)
    (h : ∀ z, bounds b z ((↑(k+1:ℕ):ℝ)/M) → |F z - v| ≤ e) :
    mass k d * ((f-g)*v - 2*e) ≤
      ∑ j ∈ points M d, F (point M a j) *
        ((if bounds b (point M a j) ((k:ℝ)/M) then f else 0) -
         (if bounds b (point M a j) ((↑(k+1:ℕ):ℝ)/M) then discount g k d else 0)) := by
  have hM : 0 < M := by omega
  have hw : (k:ℝ)/M ≤ (↑(k+1:ℕ):ℝ)/M :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ _)) (by positivity)
  have inn := lower b hM (show 2*k ≤ M by omega) ha hx F (v-e)
    (fun z hz => by linarith only [(abs_le.mp (h z (hz.mono hw))).1])
  have out := upper b hM hm ha hx F (v+e)
    (fun z hz => by linarith only [(abs_le.mp (h z hz)).2])
  have hd : 0 ≤ discount g k d := div_nonneg hg.1 (by positivity)
  have adj : (f-g)*v-2*e ≤ f*(v-e)-g*(v+e) := by
    linarith only [mul_le_mul_of_nonneg_right hf.2 he,mul_le_mul_of_nonneg_right hg.2 he]
  apply (mul_le_mul_of_nonneg_left adj (mass_pos hk d).le).trans
  calc
    _ = f * (mass k d * (v-e)) - discount g k d * (mass (k+1) d * (v+e)) := by
      rw [← mul_assoc (discount g k d),price hk]
      ring
    _ ≤ _ := by
      apply le_trans (sub_le_sub (mul_le_mul_of_nonneg_left inn hf.1)
        (mul_le_mul_of_nonneg_left out hd))
      rw [mul_sum,mul_sum,← sum_sub_distrib]
      apply sum_le_sum
      intro j _
      split_ifs <;> exact le_of_eq (by ring)

theorem select_center (I : Box) (f : Pt I.n → ℝ) (A : Fin d → Quad I.n)
    (F : Vec d → ℝ) (V e : Pt I.n → ℝ) (hk : 0 < k) (hm : 2*(k+1) ≤ M)
    (hf : ∀ x ∈ I.sites, 0 ≤ f x ∧ f x ≤ 1) (hg : 0 ≤ g ∧ g ≤ 1)
    (hF : ∀ z, 0 ≤ F z) (he : ∀ x ∈ I.sites, 0 ≤ e x)
    (h : ∀ x ∈ I.sites, ∀ z, bounds (value A x) z ((↑(k+1:ℕ):ℝ)/M) → |F z - V x| ≤ e x)
    (hs : 0 < ∑ x ∈ I.sites, ((f x-g)*V x - 2*e x)) :
    ∃ z : Vec d, Score I f (move A z) ((k:ℝ)/M) ((1+(k:ℝ)⁻¹)*((k:ℝ)/M))
      (discount g k d) := by
  rw [← ratio_width M hk]
  obtain ⟨a,ha,hx⟩ := choose_shift I A M
  by_contra! fail
  have nonpos (z : Vec d) :
      ∑ x ∈ I.sites, reward f (move A z) ((k:ℝ)/M) ((↑(k+1:ℕ):ℝ)/M) (discount g k d) x
        ≤ 0 := le_of_not_gt (fail z)
  apply (not_le_of_gt (mul_pos (mass_pos hk d) hs))
  calc
    _ ≤ ∑ x ∈ I.sites, ∑ j ∈ points M d, F (point M a j) *
        reward f (move A (point M a j)) ((k:ℝ)/M) ((↑(k+1:ℕ):ℝ)/M) (discount g k d) x := by
      rw [mul_sum]
      refine sum_le_sum fun x hxi => ?_
      simp only [reward,near_move]
      exact term_bound F hk hm ha (hx x hxi) (hf x hxi) hg (he x hxi) (h x hxi)
    _ ≤ 0 := by
      rw [sum_comm]
      refine sum_nonpos fun j _ => ?_
      rw [← mul_sum]
      exact mul_nonpos_of_nonneg_of_nonpos (hF _) (nonpos _)

end Grid
end FourTerm
