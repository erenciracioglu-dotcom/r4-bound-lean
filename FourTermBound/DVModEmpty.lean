module

public import FourTermBound.DVTruncated

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


open Grid Smoothing
namespace Rule
variable {α : Type}

def uniform (s : Finset α) (hs : s.Nonempty) : Rule α where
  nodes := s
  weight _ := (s.card:ℝ)⁻¹
  pos _ _ := by positivity
  total := by
    rw [sum_const,nsmul_eq_mul,mul_inv_cancel₀ (by exact_mod_cast (card_pos.mpr hs).ne')]
  
lemma uniform_apply (s : Finset α) (hs : s.Nonempty) (f : α → ℝ) :
    (uniform s hs).apply f = avg s f := by
  simp only [apply,uniform,← mul_sum,avg,div_eq_inv_mul]

end Rule

namespace DQ
variable {s n d k : ℕ} (D : System 0 s n 0 d k)

def empty_branch (r : Pt D.m) : Branch D where
  g := 1
  pos := Nat.one_pos
  divisor := one_dvd _
  L l := ⟨r l,0⟩
  A := 0

lemma empty_sub (r : Pt D.m) (i : Pt 0) (u : Pt s) (v : Pt n) :
    (empty_branch D r).sub i u v = r := by
  ext l
  simp [Branch.sub,empty_branch,Line.eval]

/-- Sanity check at arbitrary modulus and extra labels with both output lists empty. -/
theorem empty_expansion (x : ℝ) : Expansion D x := by
  refine ⟨Pt D.m,Rule.uniform D.inputs.support D.inputs.present,empty_branch D,?_,?_⟩
  · apply Rule.cap _ (exp_pos _).le
    intro i _
    simp only [Branch.mass,empty_branch,pow_zero,Nat.cast_one,one_mul]
    exact one_le_exp (by positivity)
  intro i b u v F _
  rw [System.conditional,Rule.uniform_apply]
  simp only [zero_add,pow_zero,one_mul]
  apply avg.congr
  intro r _
  have h (m : ℕ) (x y : Pt 0) : Matches m x y := fun i => i.elim0
  simp only [Branch.reweight,Branch.agree,Branch.adjusted,h,and_self,ite_true,empty_sub,
    Branch.mass,pow_zero,one_mul]
  congr 1
  ext l
  simp [linear]

end DQ
end FourTerm
