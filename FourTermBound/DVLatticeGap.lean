module

public import FourTermBound.DVLatticePivot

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


lemma rank_step : finrank ℝ ↥A.reduce.range + 1 = finrank ℝ ↥P.range := by
  have hle : A.reduce.ker ≤ P.ker ⊔ (ℝ ∙ point A.h) := by
    intro y hy
    have h : A.reduce y = 0 := hy
    apply Submodule.mem_sup.mpr
    refine ⟨y - A.weight y • point A.h,?_,_,Submodule.mem_span_singleton.mpr
      ⟨A.weight y,rfl⟩,sub_add_cancel _ _⟩
    rw [LinearMap.mem_ker,map_sub,map_smul]
    exact h
  have hh : point A.h ≠ 0 := by
    intro he
    exact (norm_pos_iff.mp A.pos) (by rw [he,map_zero])
  have hr := Submodule.finrank_sup_add_finrank_inf_eq P.ker (ℝ ∙ point A.h)
  rw [finrank_span_singleton hh] at hr
  have h₁ := Submodule.finrank_mono hle
  have h₂ := A.reduce.finrank_range_add_finrank_ker
  have h₃ := P.finrank_range_add_finrank_ker
  have h₄ := A.rank_drop
  omega

lemma smaller (z : Pt d) (hz : A.reduce (point z) ≠ 0) :
    ‖A.g‖ ≤ 4*‖A.reduce (point z)‖ := by
  have hn : P (point (A.adjust z)) ≠ 0 := by
    intro he
    exact hz ((A.same z).symm.trans (A.factor he))
  have ht : 3*‖A.g‖ ≤ 4*‖P (point (A.adjust z))‖ := A.short _ hn
  linarith only [ht,A.near z]

theorem gap : Gap A.reduce :=
  ⟨‖A.g‖/4,div_pos A.pos (by norm_num),fun z hz => by linarith only [A.smaller z hz]⟩

lemma small_rep (z : Pt d) (hz : A.reduce (point z) ≠ 0) :
    ‖P (point (A.adjust z))‖ ≤ 3*‖A.reduce (point z)‖ := by
  linarith only [A.smaller z hz,A.near z]

lemma integral (z : Pt d) (hz : A.reduce (point z) = 0) :
    ∃ a : ℤ, A.weight (point z) = (a : ℝ) := by
  have he : P (point (A.adjust z)) = 0 := by
    by_contra hn
    have ht : 3*‖A.g‖ ≤ 4*‖P (point (A.adjust z))‖ := A.short _ hn
    have hr := A.near z
    rw [hz,norm_zero] at hr
    linarith only [ht,hr,show 0 < ‖A.g‖ from A.pos]
  have hw : A.weight (point (A.adjust z)) = 0 := by
    rw [weight_def,he,Pi.zero_apply,zero_div]
  rw [adjust_pt,map_sub,map_smul,A.weight_one,smul_eq_mul,mul_one] at hw
  exact ⟨_,sub_eq_zero.mp hw⟩

end Pivot
end Lattice
end DL
end FourTerm
