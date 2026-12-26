module

public import FourTermBound.DVFiberOutput

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace FiberSum
open Matrix
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β]
  {A : Matrix α α ℤ} {B : Matrix α β ℤ} {z : α → ℤ} {x : β → ℤ}

variable {E : α → ℝ} {D : β → ℝ} {Y a δ : ℝ} {w : α → ℤ}
  {f : α → ℝ → ℝ} {g : β → ℝ → ℝ}

variable {M : Matrix α α ℝ} {N N' : Matrix α β ℝ} {y y' : α → ℝ} {t t' : β → ℝ}

open MeasureTheory
variable {F : (β → ℝ) → ℝ}

/-- Integer count with the continuous comparison density. The tolerance
may be zero if there are no nonpivot inputs. -/
theorem Minor.integer_count (h : Minor (rescale A E Y) a) (hA : A.det ≠ 0)
    (hY : 0 < Y) (hf : Nodes f E a) (hg : Nodes g D a)
    (hn : ∀ i j, |rescale B D Y i j| ≤ exp a)
    (hd : ∀ i, (A.det.natAbs:ℝ) ≤ D i)
    (hδ : 0 ≤ δ) (hm : ∀ i, (A.det.natAbs:ℝ) ≤ δ*D i) (z : α → ℤ) :
    ∃ ε : ℝ, |ε| ≤ exp ((82+12*Fintype.card β)*a)*δ ∧
      Y^Fintype.card α * raw A B E D f g z =
        if z ∈ lattice A B then (lattice A B).index *
          (output (rescale A E Y) (rescale B D Y) f g (target Y z)+ε) else 0 := by
  by_cases hz : z ∈ lattice A B
  · have hj : (1:ℝ) ≤ A.det.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hA
    have hi : (0:ℝ) < (lattice A B).index := by
      have hc := fraction hA B
      exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun he => by
        rw [he,mul_zero] at hc
        exact (Int.natAbs_ne_zero.mpr hA) hc.symm)
    let K := (lattice A B).index
    let v := Y^Fintype.card α * raw A B E D f g z
    let φ := output (rescale A E Y) (rescale B D Y) f g (target Y z)
    let ψ := mixed (rescale A E Y) (rescale B D Y) D f g (target Y z)
    have he : |v-(K:ℝ)*ψ| ≤ K*(exp ((81+12*Fintype.card β)*a)*δ) :=
      h.approx hA hY hf hg hn hd hδ hm hz
    have hm' : |ψ-φ| ≤ exp ((81+12*Fintype.card β)*a)*δ :=
      h.mesh hf.toShape hg.toShape hn (fun i => hj.trans (hd i)) hδ (fun i => hj.trans (hm i)) _
    refine ⟨v/K-φ,?_,?_⟩
    · apply (abs_sub_le _ ψ _).trans
      have hc : |v/K-ψ| ≤ exp ((81+12*Fintype.card β)*a)*δ := by
        have hk : (0:ℝ) < K := hi
        rw [div_sub' hk.ne',abs_div,abs_of_pos hk,div_le_iff₀ hk,mul_comm _ (K:ℝ)]
        exact he
      apply (add_le_add hc hm').trans
      rw [← add_mul,← two_mul]
      apply mul_le_mul_of_nonneg_right _ hδ
      apply (mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp a,h.low] : 2 ≤ exp a)
        (exp_pos _).le).trans
      rw [← exp_add]
      exact le_of_eq (by ring_nf)
    rw [ite_eq_left hz]
    change v = (K:ℝ)*(φ+(v/K-φ))
    rw [add_sub_cancel,mul_div_cancel₀ _ (show (K:ℝ) ≠ 0 from hi.ne')]
  refine ⟨0,by rw [abs_zero]; positivity,?_⟩
  rw [ite_eq_right hz,outside hz,mul_zero]

end FiberSum
end FourTerm
