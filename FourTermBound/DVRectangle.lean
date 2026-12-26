module

public import FourTermBound.DVCommonDiff

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DM
open scoped ComplexConjugate
variable {M N : ℕ} {θ R : ℝ}

def tone (θ : ℝ) (a : ℕ) := wave (θ*a)

lemma tone_bound (M : ℕ) (θ : ℝ) :
    ‖cavg (range M) (tone θ)‖ * |residual θ| ≤ 1/M := by
  have h : (wave θ - 1) * cavg (range M) (tone θ) =
      (tone θ M - tone θ 0) / ((M:ℝ):ℂ) := by
    rw [← cavg.mul, cavg, card_range]
    congr 1
    have he (i : ℕ) : (wave θ - 1) * tone θ i = tone θ (i+1) - tone θ i := by
      simp only [tone, Nat.cast_add, Nat.cast_one, mul_add, mul_one, wave.add, sub_one_mul]
      ring
    simp_rw [he]
    exact sum_range_sub (tone θ) M
  have ht := norm_sub_le (tone θ M) (tone θ 0)
  simp only [tone, wave.norm] at ht
  have hg := congrArg (fun z : ℂ => ‖z‖) h
  simp only [norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) M)] at hg
  have hl := mul_le_mul_of_nonneg_right (wave.lower θ) (norm_nonneg (cavg (range M) (tone θ)))
  have hd := div_le_div_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) M)
  change ‖tone θ M - tone θ 0‖ / (M:ℝ) ≤ _ at hd
  rw [add_div] at hd
  linarith only [hl,hg,hd,div_nonneg zero_le_one (Nat.cast_nonneg (α:=ℝ) M)]

def rectangle (θ : ℝ) (α β : ℕ → ℂ) (y z : ℕ) :=
  α y * (β z * tone (z*θ) y)

lemma rectangle_bound (hM : 0 < M) (N : ℕ) (θ : ℝ)
    {α β : ℕ → ℂ} (ha : ∀ y, ‖α y‖ ≤ 1) (hb : ∀ z, ‖β z‖ ≤ 1) :
    ‖cavg (range M) (fun y => cavg (range N) (rectangle θ α β y))‖ ^ 2 ≤
      avg (range N) (fun z => avg (range N) (fun t =>
        ‖cavg (range M) (tone ((z - (t:ℝ))*θ))‖)) := by
  let F := fun y z => β z * tone (z*θ) y
  have ht : (range M).Nonempty := ⟨0,mem_range.mpr hM⟩
  refine (cavg.sq_le _ ht _).trans ?_
  refine le_trans (b := avg (range M) (fun y => ‖cavg (range N) (F y)‖^2)) ?_ ?_
  · refine avg.mono fun y _ => ?_
    change ‖cavg _ (fun z => α y * F y z)‖ ^ 2 ≤ _
    rw [cavg.mul,norm_mul]
    exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (ha y)) _
  simp_rw [cavg.square (range N)]
  rw [avg.swap]
  refine avg.mono fun z _ => avg.mono fun t _ => ?_
  rw [← cavg.re]
  apply le_trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have he (y : ℕ) : F y z * conj (F y t) =
      (β z * conj (β t)) * tone ((z - (t:ℝ))*θ) y := by
    simp only [F, tone, sub_mul, wave.sub, map_mul]
    ring
  simp_rw [he, cavg.mul, norm_mul, RCLike.norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _) ((mul_le_of_le_one_right (norm_nonneg _) (hb t)).trans (hb z))

theorem rectangle_inverse (hR : 1 ≤ R) (hM : R^3 ≤ M) (hN : R ≤ N)
    {α β : ℕ → ℂ} (ha : ∀ y, ‖α y‖ ≤ 1) (hb : ∀ z, ‖β z‖ ≤ 1)
    (hl : 200/R ≤ ‖cavg (range M) (fun y => cavg (range N) (rectangle θ α β y))‖ ^ 2) :
    ∃ (q : ℕ) (b : ℤ), 0 < q ∧ (q:ℝ) ≤ 2*R ∧
      (M:ℝ) * N * |q*θ-b| ≤ R^3 := by
  have hr := zero_lt_one.trans_le hR
  have hm : (0:ℝ) < M := lt_of_lt_of_le (by positivity) hM
  have hn : (0:ℝ) < N := hr.trans_le hN
  have hm' : 0 < M := by exact_mod_cast hm
  have hn' : 0 < N := by exact_mod_cast hn
  have hx : 100/R+1/R < 200/R := by
    rw [← add_div,div_lt_div_iff_of_pos_right hr]
    norm_num
  have ht := hl.trans (rectangle_bound hm' N θ ha hb)
  rw [avg.commute] at ht
  obtain ⟨t,_,h⟩ := avg.select (hx.trans_le ht) ⟨0,mem_range.mpr hn'⟩
  let f := fun z : ℕ => ‖cavg (range M) (tone ((z - (t:ℝ))*θ))‖
  have hf (z : ℕ) : f z ≤ 1 :=
    cavg.norm_le ⟨0,mem_range.mpr hm'⟩ (fun _ _ => (wave.norm _).le)
  let S := (range N).filter (fun z => 1/R ≤ f z)
  have hs : 100*(N:ℝ) ≤ R*S.card := DK.many_terms hn' hr hf h
  have hd : R^2 * (R/M) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff₀ hm,one_mul,← pow_succ]
    exact hM
  have he (z) (hz : z ∈ S) : |residual ((z:ℝ)*θ + -(t*θ))| ≤ R/M := by
    rw [← sub_eq_add_neg,← sub_mul]
    have hl' := (mul_le_mul_of_nonneg_right (mem_filter.mp hz).2 (abs_nonneg _)).trans
      (tone_bound M (((z:ℝ)-t)*θ))
    rw [one_div,← div_eq_inv_mul,div_le_iff₀ hr,div_mul_eq_mul_div,one_mul] at hl'
    exact hl'
  obtain ⟨q,b,hq,hq',ht'⟩ := Rotation.many (filter_subset _ _) hR hN hs
    (by positivity) hd he
  refine ⟨q,b,hq,hq',?_⟩
  rw [← mul_div_assoc,← pow_succ,le_div_iff₀ hm] at ht'
  rw [mul_assoc, mul_comm (M:ℝ)]
  exact ht'

end DM
end FourTerm
