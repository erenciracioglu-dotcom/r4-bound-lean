module

public import FourTermBound.DVTableDenom

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DI.Sample DN DN.Menu DN.Parts DQ
namespace DH
variable {I J : Box} {m n d k q M N D : ℕ} {b H r c : ℝ}
    {F : Test d k} {A : DI.Item} {P : DI.Sample.Path n m} {S : Progressions m}
    {U : Fin I.n → ℕ} {w : Pt n → ℝ}

variable {f l p : ℕ} {L B : ℝ} {S₀ : DK.Frame k}
    {G : Law d k} {W : Law f k}



open Signal.Selection
variable {K₀ : Vec d →ₗ[ℝ] Vec d} {T : Vec f →ₗ[ℝ] Vec d} {M₀ : DK.Frame f}
  {P : DI.Sample.Path n J.n} {g₀ : Orbit J.n d k} {H₀ : AddSubgroup (Vec k)}


variable {j : Fin J.n} {X : Line n f}


open Signal.Selection Smoothing
variable {V : Fin n → ℕ} {M : DK.Frame f}


namespace Table
variable (A : Table M X V N L)


lemma shift_range {P : DI.Sample.Path n J.n} (hs : Sides J N)
    (hp : P.1 ∈ DI.Sample.choices J.n V) {y : Pt J.n} (hy : y ∈ J.sites) (i : Fin n) :
    |(motion P.1 y i:ℝ)| ≤ 32*((V i:ℝ)*N) := by
  change |((∑ j, y j * P.1 i j : ℤ):ℝ)| ≤ _
  rw [Int.cast_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  have he (j : Fin J.n) : |((y j * P.1 i j:ℤ):ℝ)| ≤ (V i:ℝ)*N := by
    have ht := in_band.mp (directions.mp hp i j)
    have hx : |y j| ≤ N := by
      obtain ⟨h₁,h₂⟩ := (J.mem _).mp hy j
      have h₃ := hs.sides j
      rw [abs_of_nonneg h₁]
      omega
    rw [Int.cast_mul,abs_mul,mul_comm]
    exact mul_le_mul (by exact_mod_cast ht) (by exact_mod_cast hx) (abs_nonneg _)
      (Nat.cast_nonneg _)
  simpa only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,hs.dim,Nat.cast_ofNat]
    using sum_le_sum (s:=univ) (fun j _ => he j)

lemma smooth_at {P : DI.Sample.Path n J.n} (hs : Sides J N)
    (hp : P.1 ∈ DI.Sample.choices J.n V) (hL : 100 ≤ L) (hn : (n:ℝ) ≤ L) :
    Slow J (22*L) ((realLine A.error).comp (motion P.1)) := by
  intro y hy i
  change |∑ l, A.error i l * (motion P.1 y l:ℝ)| ≤ _
  apply (abs_sum_le_sum_abs _ _).trans
  have he (l : Fin n) : |A.error i l * (motion P.1 y l:ℝ)| ≤ 32*exp (20*L) := by
    rw [abs_mul,mul_comm]
    refine (mul_le_mul_of_nonneg_right (shift_range hs hp hy l) (abs_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (A.near i l) (by norm_num)
  apply (sum_le_sum (s:=univ) (fun l _ => he l)).trans
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  have hl := add_one_le_exp L
  apply (mul_le_mul (by linarith only [hn,hl] : (n:ℝ) ≤ exp L)
    (mul_le_mul_of_nonneg_right (by linarith only [hL,hl] : 32 ≤ exp L)
      (exp_pos (20*L)).le) (by positivity) (exp_pos L).le).trans
  rw [← exp_add,← exp_add,exp_le_exp]
  exact le_of_eq (by ring)

end Table

end DH
end FourTerm
