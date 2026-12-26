module

public import FourTermBound.DVLatticeLift

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DL
namespace Lattice
open Module
variable {d n : ℕ} {P : Endo d} {x : V d} {h : Pt d}

namespace Pivot
variable (A : Pivot P)

variable (F : System A.reduce n)


def extend (hd : n ≤ d) : System P (n+1) where
  z := Fin.cons A.h (A.tail F)
  L := Fin.cons (A.lead F) F.L
  pos := by
    intro i
    cases i using Fin.cases with
    | zero => exact A.pos
    | succ i => exact A.tail_pos F i
  dual := by
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · simpa using A.lead_one F
    · simpa [eq_comm] using A.lead_zero F _
    · simpa using F.zero _ A.killed
    · simp only [Fin.cons_succ,Fin.succ_inj]
      exact (F.equal _ (A.tail_eq F _)).trans (F.dual _ _)
  full x := by
    simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
    change A.lead F x • A.g + _ = _
    rw [A.residual,sub_add_cancel]
  integral := by
    intro i z
    cases i using Fin.cases with
    | zero => exact A.lead_int F z
    | succ i => exact F.integral i z
  bound := by
    intro i x
    cases i using Fin.cases with
    | zero => exact A.lead_bound F hd x
    | succ i =>
      exact (A.tail_bound F i x).trans
        (mul_le_mul_of_nonneg_right (cost_six _ _) (norm_nonneg _))

end Pivot

def empty : System (0 : Endo d) 0 where
  z i := Fin.elim0 i
  L i := Fin.elim0 i
  pos i := Fin.elim0 i
  dual i := Fin.elim0 i
  full _ := by simp
  integral i := Fin.elim0 i
  bound i := Fin.elim0 i

lemma rank_le (P : Endo d) : finrank ℝ ↥P.range ≤ d := by
  simpa only [V,finrank_pi,Fintype.card_fin] using P.finrank_range_le

theorem system_of_rank (hg : Gap P) (hn : finrank ℝ ↥P.range = n) : Nonempty (System P n) := by
  induction n generalizing P with
  | zero =>
    have he := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hn)
    subst P
    exact ⟨empty⟩
  | succ n ih =>
    have hp : P ≠ 0 := by
      intro h
      rw [Submodule.finrank_eq_zero.mpr (LinearMap.range_eq_bot.mpr h)] at hn
      omega
    obtain ⟨A⟩ := pivot hp hg
    have hr : finrank ℝ ↥A.reduce.range = n := Nat.succ.inj (A.rank_step.trans hn)
    obtain ⟨F⟩ := ih A.gap hr
    exact ⟨A.extend F (hr ▸ rank_le A.reduce)⟩

theorem system (hg : Gap P) : Nonempty (System P (finrank ℝ ↥P.range)) :=
  system_of_rank hg rfl

end Lattice
end DL
end FourTerm
