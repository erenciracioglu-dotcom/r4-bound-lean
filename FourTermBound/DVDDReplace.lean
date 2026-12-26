module

public import FourTermBound.DVDDVerticalPivot

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing
namespace DD
variable {d k m n f q D N : ℕ} {b r L B : ℝ} {I J : Box} {u : Pt k}
  {x y : Vec d} {G : Law d 1} {T : Vec d → ℂ}

open DH DI.Sample
variable {X : Line J.n d} {Z : Pt J.n → ℝ} {φ : Vec d → ℂ}

open Matrix
namespace Volume
variable {W : Fin (J.n+d) → Twin J.n d} {v : Twin J.n d} {i j : Fin (J.n+d)}
  {ω : Vec (J.n+d)} {s : ℝ}

variable {S : Finset (Fin (J.n+d))} {K : ℝ}

/-- Full raw integer basis, before or after replacing the longer vectors. -/
structure Family (J : Box) (X : Line J.n d) (W : Fin (J.n+d) → Twin J.n d)
    (ω : Vec (J.n+d)) : Prop where
  whole : Whole W
  nonzero : vol W ≠ 0
  pos : ∀ i, 0 < ω i
  tube : ∀ i, Tube J X (W i) (ω i)

def widths (ω : Vec n) (S : Finset (Fin n)) (i : Fin n) := if i ∈ S then 1 else ω i

lemma charge_bound (h : Family J X W ω) (hk : 0 ≤ K)
    (hs : ∀ i ∈ S, exp (-K) ≤ ω i) :
    charge J d (widths ω S) ≤ exp (((J.n+d:ℕ):ℝ)*K) * charge J d ω := by
  have he (i) : widths ω S i ≤ exp K*ω i := by
    unfold widths
    split
    next hi =>
      have ht := mul_le_mul_of_nonneg_left (hs i hi) (exp_pos K).le
      rwa [← exp_add,add_neg_cancel,exp_zero] at ht
    exact le_mul_of_one_le_left (h.pos _).le (one_le_exp hk)
  have hp (i) : 0 ≤ widths ω S i := by unfold widths; split; norm_num; exact (h.pos _).le
  have hh := prod_le_prod₀ (s:=univ) (fun i _ => hp i) (fun i _ => he i)
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,← exp_nat_mul] at hh
  unfold charge
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)).trans
  exact le_of_eq (by ring)

def unit (m : ℕ) (j : Fin d) := vertical m (asReal (axis j))

lemma unit_tube (j : Fin d) : Tube J X (unit J.n j) 1 := by
  apply Tube.vertical zero_le_one
  intro i
  rw [axis_real,Pi.single_apply]
  split <;> norm_num

lemma Family.swap (h : Family J X W ω) (i : Fin (J.n+d))
    (hs : ∀ j, charge J d ω < ω i * J.H j) :
    ∃ k : Fin d, Family J X (Function.update W i (unit J.n k)) (Function.update ω i 1) := by
  obtain ⟨k,hk⟩ := pivot h.tube (h.pos i) h.whole h.nonzero hs
  refine ⟨k,?_,hk,?_,?_⟩
  · simpa only [unit,lattice,vertical,asReal_zero] using h.whole.update i 0 (axis k)
  · intro j
    rw [Function.update_apply]
    split
    · exact zero_lt_one
    exact h.pos _
  intro j
  rw [Function.update_apply,Function.update_apply]
  split
  · exact unit_tube _
  exact h.tube _

end Volume

end DD
end FourTerm
