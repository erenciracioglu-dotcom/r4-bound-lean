module

public import FourTermBound.DVSliceLen

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing
variable {n a l : ℕ} {x t : ℝ} {V : Progressions n} {R : Blocks n a l} {N : Vec a}

/-- The coordinates on one list of actual axes, after the restriction of DT.
N is the positive square root of the axis scale. -/
structure Actual (x t : ℝ) (R : Blocks n a l) (V : Progressions n) (N : Vec a) : Prop where
  size : ∀ i, exp (5*x) ≤ N i
  limit : ∀ i, N i^2 ≤ t^1000
  origin : R.offset = 0
  step : (V.step:ℝ) ≤ exp (x^250)
  lin : ∀ i, Subaxis x V (R.r i) (N i^2)
  paired : ∀ i j, Subaxis x V (R.x i j) (N i) ∧ Subaxis x V (R.y i j) (N i)

theorem Blocks.locate (R : Blocks n a l) (j : Fin n) :
    ∃ i, j = R.r i ∨ ∃ b, j = R.x i b ∨ j = R.y i b := by
  obtain ⟨⟨i,c⟩,rfl⟩ := R.index.surjective j
  refine ⟨i,?_⟩
  by_cases hc : c.val = 0
  · left
    rw [show c = 0 from Fin.ext hc]
    rfl
  right
  by_cases he : c.val % 2 = 0
  · refine ⟨⟨c.val/2-1,by omega⟩,Or.inr ?_⟩
    apply congrArg R.index
    refine Prod.ext rfl ?_
    apply Fin.ext
    dsimp
    omega
  · refine ⟨⟨c.val/2,by omega⟩,Or.inl ?_⟩
    apply congrArg R.index
    refine Prod.ext rfl ?_
    apply Fin.ext
    dsimp
    omega

namespace Actual
variable (h : Actual x t R V N)
include h

lemma pos (i : Fin a) : 0 < N i := (exp_pos _).trans_le (h.size i)

lemma sq_size (hx : 100 ≤ x) (i : Fin a) : exp (5*x) ≤ N i^2 :=
  (h.size i).trans (le_self_pow₀ ((one_le_exp_iff.mpr (by linarith only [hx])).trans (h.size i))
    (by decide))

lemma variable_bound (hx : 100 ≤ x) (z : Pt n) (hz : z ∈ V.support) : Bounded (asReal z) (t^1000) := by
  intro j
  obtain ⟨i,hi⟩ := R.locate j
  have hh : 1 ≤ N i := (one_le_exp_iff.mpr (by linarith only [hx])).trans (h.size i)
  have hu := (le_self_pow₀ hh (by decide : (2:ℕ) ≠ 0)).trans (h.limit i)
  rcases hi with h₁|⟨b,h₁|h₁⟩ <;> subst j
  · exact (((h.lin i).bounds hx (sq_nonneg _)).2 z hz).trans (h.limit i)
  · exact (((h.paired i b).1.bounds hx (h.pos i).le).2 z hz).trans hu
  · exact (((h.paired i b).2.bounds hx (h.pos i).le).2 z hz).trans hu

lemma load (hx : 100 ≤ x) (ha : (a:ℝ) ≤ x) (z : Pt a) :
    R.loads V (DJ.squares N) z ≤ exp (x^253) :=
  R.load_cap V z (fun i => pow_pos (h.pos i) 2) hx ha (j:=252)
    (fun i => (h.lin i).length hx (h.sq_size hx i))

lemma output (hx : 100 ≤ x) (hn : (n:ℝ) ≤ x) (z : Pt n) (hz : z ∈ V.support) (i : Fin a) :
    |(R.products z i:ℝ)| ≤ exp (x^253)*N i^2 := by
  have h₁ := ((h.lin i).bounds hx (sq_nonneg _)).2 z hz
  have h₂ (j : Fin l) : |(z (R.x i j):ℝ)*z (R.y i j)| ≤ N i^2 := by
    rw [abs_mul,sq]
    exact mul_le_mul (((h.paired i j).1.bounds hx (h.pos i).le).2 z hz)
      (((h.paired i j).2.bounds hx (h.pos i).le).2 z hz) (abs_nonneg _) (h.pos i).le
  have h₃ : (l:ℝ) ≤ x := by
    have h₄ := Nat.le_mul_of_pos_left (2*l+1) (show 0 < a from lt_of_le_of_lt (Nat.zero_le _) i.isLt)
    rw [R.size] at h₄
    exact le_trans (by exact_mod_cast (show l ≤ n by omega) : (l:ℝ) ≤ n) hn
  have h₄ : 1+(l:ℝ) ≤ exp (x^253) := by
    linarith only [h₃,le_self_pow₀ (show 1 ≤ x by linarith only [hx]) (by decide : (253:ℕ) ≠ 0),
      add_one_le_exp (x^253)]
  simp only [Blocks.products,h.origin,Pi.zero_apply,zero_add,Int.cast_add,Int.cast_sum,Int.cast_mul]
  apply le_trans (abs_add_le _ _)
  apply le_trans (add_le_add h₁ ((abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun j _ => h₂ j))))
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  simpa only [add_mul,one_mul] using mul_le_mul_of_nonneg_right h₄ (sq_nonneg (N i))

lemma big (hx : 100 ≤ x) (hn : (n:ℝ) ≤ x)
    (hb : ∀ i, exp (x^100000) < N i ^ 2) : DJ.Big x R V N := by
  have hx' : 1 ≤ x := by linarith only [hx]
  have he : x^250 ≤ x^253 := pow_le_pow_right₀ hx' (by decide)
  have length (j : Fin n) (M : ℝ) (hm : Subaxis x V j M) (hs : exp (5*x) ≤ M) :
      DJ.Length (x^253) M (V.len j) := by
    have hp := ((exp_pos _).trans_le hs).le
    exact ⟨(mul_le_mul_of_nonneg_left (exp_monotone (neg_le_neg
      (pow_le_pow_right₀ hx' (by decide : 252 ≤ 253)))) hp).trans (hm.length hx hs),
      (hm.bounds hx hp).1.trans (le_mul_of_one_le_right hp
        (one_le_exp_iff.mpr (pow_nonneg (zero_le_one.trans hx') _)))⟩
  exact ⟨h.pos,hb,h.step.trans (exp_monotone he),fun i => length _ _ (h.lin i) (h.sq_size hx i),
    fun i j => ⟨length _ _ (h.paired i j).1 (h.size i),length _ _ (h.paired i j).2 (h.size i)⟩,
    h.output hx hn⟩

end Actual
end FourTerm
