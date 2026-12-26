module

public import FourTermBound.DVDESums

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DE
variable {I : Box} {m n d k q D Q t : ℕ} {a b c u v r R L : ℝ}
  {V W : Progressions I.n} {x y : Vec I.n}

variable {z w : Pt I.n}

variable {A : Pt m →+ Vec I.n} {p : Pt m}

lemma Sums.bound (hs : Sums I A L D t) (hl : 10 ≤ L) (ht : (t:ℝ) ≤ exp L) :
    (t:ℝ) ≤ 6*m*L := by
  obtain ⟨S,hc,hb⟩ := hs
  let N := ⌈exp (2*L)⌉₊
  let T : Finset (Pt m) := Fintype.piFinset fun _ => Icc (-(N:ℤ)) (N:ℤ)
  have hin : S ⊆ T := by
    intro s hx
    apply Fintype.mem_piFinset.mpr
    intro i
    have h' := ((hb _ hx).1 i).trans (mul_le_mul_of_nonneg_right ht (exp_pos L).le)
    rw [← exp_add,← two_mul] at h'
    have hN : |(s i:ℝ)| ≤ N := h'.trans (Nat.le_ceil _)
    exact mem_Icc.mpr (abs_le.mp (by exact_mod_cast hN : |s i| ≤ (N:ℤ)))
  have hcard : T.card = (2*N+1)^m := by
    have he : (Icc (-(N:ℤ)) (N:ℤ)).card = 2*N+1 := by rw [Int.card_Icc]; omega
    simp only [T,Fintype.card_piFinset,he,prod_const,card_univ,Fintype.card_fin]
  have hcost : 2*(N:ℝ)+1 ≤ exp (3*L) := by
    have h₁ : (N:ℝ) ≤ exp (2*L)+1 := (Nat.ceil_lt_add_one (exp_pos _).le).le
    have h₂ : 5 ≤ exp L := by linarith only [hl,add_one_le_exp L]
    rw [show 3*L = 2*L+L by ring,exp_add]
    linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (exp_pos (2*L)).le,
      one_le_exp (show 0 ≤ 2*L by linarith only [hl])]
  have hn := hc.symm.le.trans ((card_le_card hin).trans hcard.le)
  have hr : (2:ℝ)^t ≤ (2*(N:ℝ)+1)^m := by exact_mod_cast hn
  have ht' := hr.trans (pow_le_pow_left₀ (by positivity) hcost m)
  rw [← exp_nat_mul,← exp_log (by norm_num : (0:ℝ) < 2),← exp_nat_mul,exp_le_exp] at ht'
  have hw : 1/2 ≤ log 2 := by
    have hk := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
    rw [log_inv] at hk
    linarith only [hk]
  linarith only [ht',mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α:=ℝ) t)]

end DE
end FourTerm
