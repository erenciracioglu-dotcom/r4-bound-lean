module

public import FourTermBound.DVDLAxes

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local MeasureTheory
attribute [local irreducible] B P T rank E K
namespace DT
variable {p d m k C : ℕ} {w t δ : ℝ} {I : Box} {U : Fiber I d} {S : Setup p w U m k}
    {O : Outputs S} {M : Modular O} {f : Pt I.n → ℝ}



open Filter
variable {D : Vec O.a → ℝ}

namespace DL
variable {a : ℕ} {W : Kernel d} {v δ₀ : ℝ}

namespace Axes
variable (A : Axes O)
def express (r : Vec O.a) (i : Fin d) := ∑ j, r j * A.col j i

lemma project (r : Vec O.a) : mat O.E (A.express r) = r := by
  funext j
  simp only [mat,express,mul_sum]
  rw [sum_comm]
  have he (l : Fin O.a) :
      ∑ i, O.E j i * (r l*A.col l i) = r l * mat O.E (A.col l) j := by
    rw [mat,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp_rw [he,A.inverse]
  simp

lemma express_small (hb : 100 ≤ B p) (ha : (O.a:ℝ) ≤ B p)
    {r : Vec O.a} (hr : Bounded r (2*reach (B p))) :
    Bounded (A.express r) (1/4) := by
  intro i
  apply (abs_sum_le_sum_abs _ _).trans
  have ht (j : Fin O.a) (_ : j ∈ univ) : |r j * A.col j i| ≤ 2*reach (B p)*2 := by
    rw [abs_mul]
    exact mul_le_mul (hr j) (A.small j i) (abs_nonneg _) (by unfold reach;positivity)
  apply (sum_le_sum ht).trans
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,reach,exp_neg,← one_div]
  field_simp
  linarith only [hb,ha,add_one_le_exp (B p^4),power_step hb (by decide : 1 < 4)]

lemma lift_sum (v : ℝ) (r : Vec O.a) (l : Fin O.a → Pt d)
    (h : ∀ j, U.W.mem (fun i => v*r j*A.col j i + l j i)) :
    ∃ z, U.W.mem z ∧ ∀ i, ∃ n : ℤ, z i = v*A.express r i + n := by
  refine ⟨_,together (X:=fun j i => v*r j*A.col j i + l j i) h,fun i => ⟨∑ j, l j i,?_⟩⟩
  simp only [express,mul_sum,Int.cast_sum,mul_assoc,sum_add_distrib]

theorem motion (call : Call p C δ w t I f U) (A : Axes O) : Motion O := by
  intro y hy
  choose r l hr hl using fun j => (A.lifts j).rounded (exp_pos _) (y j)
  have hb := call.forecast.large
  have ha := O.dims
  have hn : (O.a:ℝ) ≤ B p :=
    (Nat.cast_le.mpr (show O.a ≤ d by omega)).trans call.capacity
  have hh : (exp (3*E p))⁻¹ ≤ reach (B p) := by
    rw [← exp_neg,reach,exp_le_exp]
    linarith only [dm_power hb (by decide : 4 ≤ 10^25),dm_long hb]
  have hx : Bounded r (2*reach (B p)) := by
    intro j
    have h := (abs_add_le (r j-y j) (y j)).trans (add_le_add ((hr j).trans hh) (hy j))
    rwa [sub_add_cancel,← two_mul] at h
  obtain ⟨z,hz,hu⟩ := A.lift_sum _ r l hl
  refine ⟨z,A.express r,hz,A.express_small hb hn hx,hu,?_⟩
  rw [A.project,exp_neg]
  exact hr

end Axes
end DL
end DT
end FourTerm
