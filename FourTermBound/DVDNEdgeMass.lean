module

public import FourTermBound.DVDNEdge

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

open DT.Strip

lemma tick_mass (call : Call p C δ w t I f U) (j : Fin I.n) (u : ℝ) (i : Pt I.n) :
    avg (ticks I j) (fun z => edge p j u (normalized I (Function.update i j z))) ≤
      19*tau (B p) := by
  let y (z : ℤ) := normalized I (Function.update i j z)
  let S := (ticks I j).filter (fun z => |y z j-u| ≤ 9*tau (B p))
  have he : 0 < tau (B p) := exp_pos _
  have hh : 0 < (I.H j:ℝ) := by exact_mod_cast I.pos j
  have hs : (S.card:ℝ) ≤ 18*tau (B p)*I.H j+1 := by
    apply diameter (by positivity)
    intro x hx z hz
    have hl := (abs_sub _ _).trans (add_le_add (mem_filter.mp hx).2 (mem_filter.mp hz).2)
    simp only [y,normalized,Function.update_self,sub_sub_sub_cancel_right,
      ← sub_div,abs_div,abs_of_pos hh] at hl
    rw [← div_le_iff₀ hh]
    linarith only [hl]
  apply (avg.mono (fun z _ => edge_minor p j u (y z))).trans
  rw [avg,size,div_le_iff₀ hh]
  simp only [indicator,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  change (S.card:ℝ) ≤ _
  linarith only [hs,edge_scale call j]

lemma edge_avg (call : Call p C δ w t I f U) (j : Fin I.n) (u : ℝ) :
    avg I.sites (fun i => edge p j u (normalized I i)) ≤ 19*tau (B p) := by
  rw [refresh j]
  exact avg.bound I.present fun i _ => tick_mass call j u i

lemma edge_mass (call : Call p C δ w t I f U) (j : Fin I.n) (u : ℝ) :
    avg I.sites (fun i => barrier p w U i * edge p j u (normalized I i)) ≤
      share p w U * (19*tau (B p)) + exp (-(E p^6)) := by
  apply (boundary_product call (edge_bound p j u) (edge_lip call.forecast.large j u)).trans
  exact add_le_add (mul_le_mul_of_nonneg_left (edge_avg call j u)
    ((exp_pos _).le.trans (share_lower call))) le_rfl

end DN
end FourTerm
