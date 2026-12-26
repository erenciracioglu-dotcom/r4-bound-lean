module

public import FourTermBound.DVInversion
public import FourTermBound.DVLoadCap

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DJ
open Grid Smoothing
variable {n a l d k C : ℕ} {b : ℝ} {R : Blocks n a l} {U : Progressions n}
  {F : Test d k} {g : Orbit n d k} {N : Vec a} {M : Fin a → ℕ}

lemma Input.axes (h : Input C b R U F N) : (a:ℝ) ≤ b := by
  have h₀ : a ≤ n := by rw [← R.size]; exact Nat.le_mul_of_pos_right _ (by omega)
  exact le_trans (by exact_mod_cast (show a ≤ n+d+k+10 by omega)) h.count

lemma Input.scale_pos (h : Input C b R U F N) (i : Fin a) : 0 < N i :=
  (exp_pos _).trans_le (h.scales i)

lemma Input.mesh_pos (h : Input C b R U F N) (hm : Factors b N M) (i : Fin a) : 0 < M i :=
  Nat.cast_pos (α:=ℝ) |>.mp ((mul_pos (exp_pos _) (sq_pos_of_pos (h.scale_pos i))).trans_le
    (hm i).1)

lemma Input.separate (h : Input C b R U F N) (hm : Factors b N M)
    {z : Pt a} (hz : ∀ i, |(z i:ℝ)| ≤ 2*exp (5*b)*N i^2)
    (t) (ht : t ∈ U.support) (i : Fin a) : |(R.products t-z) i| < M i := by
  have h₁ : 3*exp (5*b) < exp (6*b) := by
    rw [show 6*b = b+5*b by ring,exp_add]
    exact mul_lt_mul_of_pos_right (by linarith only [add_one_le_exp b,h.data.large]) (exp_pos _)
  have h₂ := (mul_lt_mul_of_pos_right h₁ (sq_pos_of_pos (h.scale_pos i))).trans_le (hm i).1
  have h₃ : |(R.products t i:ℝ) - z i| < M i := by
    apply (abs_sub _ _).trans_lt
    linarith only [hz i,h.range t ht i,h₂]
  rw [Pi.sub_apply]
  exact_mod_cast h₃

lemma Input.either (h : Input C b R U F N) {z v : Pt a} {q : ℕ}
    (hv : v ∈ boxShifts (squares N) (exp (-(b^151))) q)
    (hs : ∃ t ∈ U.support, R.products t = z ∨ R.products t = z+v) :
    (∀ i, |(z i:ℝ)| ≤ 2*exp (5*b)*N i^2) ∧
      (∀ i, |((z+v) i:ℝ)| ≤ 2*exp (5*b)*N i^2) := by
  have hb : 0 ≤ b := by linarith only [h.data.large]
  have he (i : Fin a) : |(v i:ℝ)| ≤ exp (5*b)*N i^2 :=
    (mem_shifts.mp (Fintype.mem_piFinset.mp hv i)).1.trans (mul_le_mul_of_nonneg_right
      (exp_monotone (by linarith only [hb,pow_nonneg hb 151])) (sq_nonneg _))
  obtain ⟨t,ht,ht'⟩ := hs
  have hr := h.range t ht
  rcases ht' with e|e <;> rw [e] at hr <;> constructor <;> intro i
  all_goals
    have h₁ := abs_le.mp (hr i)
    have h₂ := abs_le.mp (he i)
    try simp only [Pi.add_apply,Int.cast_add] at h₁ ⊢
    rw [abs_le]
    constructor <;> linarith only [h₁,h₂]

lemma Input.cost (h : Input C b R U F N) (hm : Factors b N M) (hb : 100 ≤ b) (z : Pt a) :
    ((∏ i, M i : ℕ):ℝ) * (((U.support.filter fun t => R.products t = z).card:ℝ) *
        exp (-(b^4)) / U.support.card) ≤ exp (b^3)*exp (-(b^4)) := by
  have hl (i : Fin a) : (M i:ℝ)*exp (-(b^2)) ≤ U.len (R.r i) := by
    apply le_trans _ (h.lin i).1
    apply le_trans (mul_le_mul_of_nonneg_right (hm i).2 (exp_pos _).le)
    rw [mul_comm (exp _),mul_assoc,← exp_add]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [exp_le_exp]
    nlinarith only [hb]
  have hh := R.load_cap U z (S:=fun i => M i) (fun i => by exact_mod_cast h.mesh_pos hm i)
    hb h.axes hl
  rw [Blocks.load_ratio,massFactor] at hh
  rw [Nat.cast_prod]
  apply le_trans _ (mul_le_mul_of_nonneg_right hh (exp_pos (-(b^4))).le)
  exact le_of_eq (by ring)

end DJ
end FourTerm
