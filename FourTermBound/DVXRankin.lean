module

public import FourTermBound.DVXCut

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DX
variable {d : ℕ}

/-- The size of a natural number on the scale `q`, at least one. -/
def scaleUp (q t : ℕ) : ℝ := max 1 ((t:ℝ)/q)

lemma scaleUp_one (q t : ℕ) : 1 ≤ scaleUp q t := le_max_left _ _

lemma scaleUp_pos (q t : ℕ) : 0 < scaleUp q t := lt_of_lt_of_le one_pos (scaleUp_one q t)

/-- The weight of Rankin's trick. -/
def rankin (q t : ℕ) : ℝ := 1/(scaleUp q t)^2

lemma rankin_nonneg (q t : ℕ) : 0 ≤ rankin q t := by
  unfold rankin
  positivity

lemma rankin_le_one (q t : ℕ) : rankin q t ≤ 1 := by
  unfold rankin
  rw [div_le_one (pow_pos (scaleUp_pos q t) 2)]
  exact one_le_pow₀ (scaleUp_one q t)

lemma rankin_tail (q j : ℕ) (hq : 0 < q) :
    rankin q (q+1+j) ≤ (q:ℝ)^2/((q:ℝ)+j) - (q:ℝ)^2/((q:ℝ)+(j+1:ℕ)) := by
  have hQ : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have ha : (0:ℝ) < (q:ℝ)+j := by positivity
  have hb : (0:ℝ) < (q:ℝ)+(j+1:ℕ) := by positivity
  have hM2 := pow_pos (scaleUp_pos q (q+1+j)) 2
  have hT : ((q+1+j:ℕ):ℝ) = (q:ℝ)+(j+1:ℕ) := by
    push_cast
    ring
  have h1 : ((q+1+j:ℕ):ℝ) ≤ (q:ℝ) * scaleUp q (q+1+j) := by
    have h := mul_le_mul_of_nonneg_left (le_max_right (1:ℝ) (((q+1+j:ℕ):ℝ)/q)) hQ.le
    rw [mul_div_cancel₀ _ hQ.ne'] at h
    exact h
  rw [hT] at h1
  have h3 : (q:ℝ)+j ≤ (q:ℝ)+(j+1:ℕ) := by
    push_cast
    linarith only []
  have hab : ((q:ℝ)+j) * ((q:ℝ)+(j+1:ℕ)) ≤ (q:ℝ)^2 * (scaleUp q (q+1+j))^2 :=
    calc ((q:ℝ)+j) * ((q:ℝ)+(j+1:ℕ)) ≤ ((q:ℝ)+(j+1:ℕ)) * ((q:ℝ)+(j+1:ℕ)) :=
          mul_le_mul_of_nonneg_right h3 hb.le
      _ = ((q:ℝ)+(j+1:ℕ))^2 := (sq _).symm
      _ ≤ ((q:ℝ) * scaleUp q (q+1+j))^2 := pow_le_pow_left₀ hb.le h1 2
      _ = (q:ℝ)^2 * (scaleUp q (q+1+j))^2 := mul_pow _ _ _
  have e : (q:ℝ)^2 * ((q:ℝ)+(j+1:ℕ)) - ((q:ℝ)+j) * (q:ℝ)^2 = (q:ℝ)^2 := by
    push_cast
    ring
  unfold rankin
  rw [div_sub_div _ _ ha.ne' hb.ne',le_div_iff₀ (mul_pos ha hb),div_mul_eq_mul_div,
    div_le_iff₀ hM2,one_mul,e]
  exact hab

/-- The weights of Rankin's trick have a bounded sum. -/
lemma rankin_sum (q : ℕ) (hq : 0 < q) (n : ℕ) :
    ∑ t ∈ range n, rankin q t ≤ 2*(q:ℝ)+1 := by
  have hQ : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have hsub : ∑ t ∈ range n, rankin q t ≤ ∑ t ∈ range (q+1+n), rankin q t :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun t _ _ => rankin_nonneg q t)
  rw [sum_range_add] at hsub
  have h1 : ∑ t ∈ range (q+1), rankin q t ≤ (q:ℝ)+1 := by
    apply (sum_le_sum fun t _ => rankin_le_one q t).trans
    rw [sum_const,card_range,nsmul_eq_mul,mul_one]
    push_cast
    exact le_rfl
  have h2 : ∑ j ∈ range n, rankin q (q+1+j) ≤ (q:ℝ) := by
    apply (sum_le_sum fun j _ => rankin_tail q j hq).trans
    have ht := sum_range_sub' (fun j : ℕ => (q:ℝ)^2/((q:ℝ)+(j:ℝ))) n
    simp only [Nat.cast_zero,add_zero] at ht
    rw [ht]
    have e : (q:ℝ)^2/(q:ℝ) = q := by rw [sq,mul_self_div_self]
    have hp : 0 ≤ (q:ℝ)^2/((q:ℝ)+(n:ℝ)) := by positivity
    linarith only [e,hp]
  linarith only [hsub,h1,h2]

/-- Rankin's trick: the number of vectors of natural numbers below `K`
whose sizes on the scale `q` have product at most `X`. -/
theorem rankin_count (q : ℕ) (hq : 0 < q) (K : ℕ) (X : ℝ) :
    (((Fintype.piFinset fun _ : Fin d => range K).filter
      (fun a => ∏ j, scaleUp q (a j) ≤ X)).card : ℝ) ≤ X^2 * (2*(q:ℝ)+1)^d := by
  have h1 : (((Fintype.piFinset fun _ : Fin d => range K).filter
      (fun a => ∏ j, scaleUp q (a j) ≤ X)).card : ℝ) =
      ∑ _a ∈ (Fintype.piFinset fun _ : Fin d => range K).filter
        (fun a => ∏ j, scaleUp q (a j) ≤ X), (1:ℝ) := by
    rw [sum_const,nsmul_eq_mul,mul_one]
  rw [h1]
  have h2 : ∀ a ∈ (Fintype.piFinset fun _ : Fin d => range K).filter
      (fun a => ∏ j, scaleUp q (a j) ≤ X), (1:ℝ) ≤ X^2 * ∏ j, rankin q (a j) := by
    intro a ha
    have hP := (mem_filter.mp ha).2
    have hpos : 0 < ∏ j, scaleUp q (a j) := prod_pos fun j _ => scaleUp_pos q (a j)
    have e : ∏ j, rankin q (a j) = 1/(∏ j, scaleUp q (a j))^2 := by
      unfold rankin
      rw [prod_div_distrib,prod_const_one,prod_pow]
    rw [e,mul_one_div,le_div_iff₀ (pow_pos hpos 2),one_mul]
    exact pow_le_pow_left₀ hpos.le hP 2
  apply (sum_le_sum h2).trans
  apply (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun a _ _ =>
    mul_nonneg (sq_nonneg X) (prod_nonneg fun j _ => rankin_nonneg q (a j)))).trans
  rw [← mul_sum,← prod_univ_sum (fun _ : Fin d => range K) (fun _ t => rankin q t)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg X)
  rw [prod_const,card_univ,Fintype.card_fin]
  exact pow_le_pow_left₀ (sum_nonneg fun t _ => rankin_nonneg q t) (rankin_sum q hq K) d

/-- The integer vectors with entries of absolute value at most `K` whose
sizes on the scale `q` have product at most `X`. -/
def meshSet (d q K : ℕ) (X : ℝ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset fun _ : Fin d => Icc (-(K:ℤ)) K).filter
    (fun z => ∏ j, scaleUp q (z j).natAbs ≤ X)

/-- The mesh set has at most `2^d * X^2 * (2q+1)^d` elements, whatever the
range `K`. -/
theorem mesh_count (q : ℕ) (hq : 0 < q) (K : ℕ) (X : ℝ) :
    ((meshSet d q K X).card : ℝ) ≤ 2^d * (X^2 * (2*(q:ℝ)+1)^d) := by
  have hinj : (meshSet d q K X).card ≤ ((univ : Finset (Fin d → Bool)) ×ˢ
      ((Fintype.piFinset fun _ : Fin d => range (K+1)).filter
        (fun a => ∏ j, scaleUp q (a j) ≤ X))).card := by
    apply card_le_card_of_injOn
      (fun z : Fin d → ℤ => (fun j => decide (0 ≤ z j),fun j => (z j).natAbs))
    · intro z hz
      unfold meshSet at hz
      simp only [mem_coe] at hz ⊢
      rw [mem_filter,Fintype.mem_piFinset] at hz
      rw [mem_product,mem_filter,Fintype.mem_piFinset]
      refine ⟨mem_univ _,fun j => ?_,hz.2⟩
      have hj := mem_Icc.mp (hz.1 j)
      rw [mem_range]
      show (z j).natAbs < K+1
      omega
    · intro z _ z' _ he
      funext j
      have h1 : decide (0 ≤ z j) = decide (0 ≤ z' j) := congrFun (congrArg Prod.fst he) j
      have h2 : (z j).natAbs = (z' j).natAbs := congrFun (congrArg Prod.snd he) j
      rw [decide_eq_decide] at h1
      omega
  have hnat : (meshSet d q K X).card ≤ 2^d *
      ((Fintype.piFinset fun _ : Fin d => range (K+1)).filter
        (fun a => ∏ j, scaleUp q (a j) ≤ X)).card :=
    hinj.trans (le_of_eq (by
      rw [card_product,card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]))
  have hreal : ((meshSet d q K X).card : ℝ) ≤ 2^d *
      (((Fintype.piFinset fun _ : Fin d => range (K+1)).filter
        (fun a => ∏ j, scaleUp q (a j) ≤ X)).card : ℝ) := by
    exact_mod_cast hnat
  exact hreal.trans (mul_le_mul_of_nonneg_left (rankin_count q hq (K+1) X) (by positivity))

end DX
end FourTerm
