module

public import FourTermBound.DVEliminateTarget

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


open DK

namespace Clearing
variable (Q : Clearing T B)

lemma height (hT : LowMap B T) (hd : (d:ℝ) ≤ L) (hb : 0 ≤ B)
    {p : Eqn d f} (h : smallRow p.1 (exp L) ∧ smallRow p.2 (exp L)) :
    smallRow (Q.reduce p) (exp (B+(L+(L+B)+1))) := by
  intro j
  have hl : 0 ≤ L := (Nat.cast_nonneg _).trans hd
  have he : Bounded (Pi.single j 1 : Vec f) 1 := by
    intro i
    simp only [Pi.single_apply]
    split <;> simp
  have hh : Bounded (T (Pi.single j 1)) (exp B) := by
    simpa only [mul_one] using hT.size _ 1 zero_le_one he
  have hx := row_cap h.1 hh (exp_pos _).le
  have hy : (d:ℝ)*(exp L*exp B) ≤ exp (L+(L+B)) := by
    rw [exp_add,exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith only [hd,add_one_le_exp L]) (by positivity)
  have hz := (h.2 j).trans (exp_monotone
    (show L ≤ L+(L+B) by linarith only [hb,hl]))
  rw [Q.at_axis,abs_mul,Nat.abs_cast,exp_add]
  apply mul_le_mul Q.denom _ (abs_nonneg _) (exp_pos _).le
  apply (abs_add_le _ _).trans
  apply (add_le_add (hx.trans hy) hz).trans
  rw [exp_add (L+(L+B)) 1,← mul_two]
  exact mul_le_mul_of_nonneg_left (by linarith only [add_one_le_exp 1]) (exp_pos _).le

end Clearing

end DH
end FourTerm
