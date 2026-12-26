module

public import FourTermBound.DVDNSite

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DN
variable {p d C : ℕ} {w t c δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

variable {n a l m : ℕ} {b : ℝ}

open DT

variable {A : Chart p w U}

namespace Spatial
variable (R : Spatial A)

/-- The exact spatial equality at every site, before any comparison
of counting and real averages. -/
lemma split (z : Pt A.total) (i : Fin I.n) :
    (R.site z i:ℝ)/I.H i =
      R.frame.atReal (label A z ∘ A.first) (label A z ∘ A.extra) i + R.error z i := by
  have hf (j : Fin I.n) : R.rem i (A.first j) = 0 := by
    rw [rem,A.first_idx,ite_eq_right (by omega)]
  have he (j : Fin 32) : R.rem i (A.extra j) = 0 := by
    rw [rem,A.extra_idx,ite_eq_right (by omega)]
  have hp (j : Fin (DS.rest p A.a)) : R.rem i (A.paired j) = R.slope i (A.paired j) := by
    rw [rem,A.paired_idx,ite_eq_left (by omega)]
  have hs (j : Fin A.actual) : R.rem i (A.short j) = R.slope i (A.short j) := by
    rw [rem,A.short_idx,Chart.longs,ite_eq_left (by omega)]
  rw [raw,A.sum_parts,error,A.sum_parts]
  simp only [hf,he,hp,hs,zero_mul,sum_const_zero,zero_add,slope_first,slope_extra,
    Frame.atReal,Matrix.mulVec,dotProduct,Function.comp_apply,add_assoc]

theorem into {z : Pt A.total} (h : z ∈ A.box.sites) : R.site z ∈ I.sites := by
  rw [I.mem]
  intro i
  have hp : 0 < (I.H i:ℝ) := by exact_mod_cast I.pos i
  have hr := (R.small h i).trans (div_le_div_of_nonneg_right (sigma_tau A.big) (by norm_num))
  have hh : 0 < (R.site z i:ℝ)/I.H i ∧ (R.site z i:ℝ)/I.H i < 1 := by
    rw [R.split]
    exact R.frame.narrow.inside (exp_pos _) i (R.frame.tail_le i)
      (fun j => label_bound h (A.first j)) (fun j => label_bound h (A.extra j))
      (R.frame.hx i) (R.frame.hz i) hr
  rw [lt_div_iff₀ hp,zero_mul,div_lt_one hp] at hh
  exact ⟨by exact_mod_cast hh.1.le,by exact_mod_cast hh.2⟩

def cut (h : Set.InjOn R.site (A.box.sites : Set (Pt A.total))) : Cut A.box I :=
  ⟨R.base,R.lin,fun _ hz => R.into hz,h⟩

end Spatial
end DN
end FourTerm
