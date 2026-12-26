module

public import FourTermBound.DVDMTest
public import FourTermBound.DVCommonQ

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DM
open Grid Local Fourier
variable {I : Box} {d n : ℕ} {U : Fiber I d} {b : ℝ}

structure Quality (U : Fiber I d) (b : ℝ) : Prop where
  large : 100 ≤ b
  dim : (I.n:ℝ) ≤ b
  ok : ∃ L : ℝ, b^18 ≤ L ∧ I.Long (L^10) ∧ Ranked U (exp L)

def Visible (W : Kernel d) (a : Pt d) := ∃ z, W.mem z ∧ rowValue a z ≠ 0

lemma Quality.inside (h : Quality U b) (i : Pt I.n) : U.W.mem (value U.C i) := by
  obtain ⟨_,_,_,h₀⟩ := h.ok
  exact h₀.inside i

open DK in
theorem site (h : Quality U b) {a : Pt d}
    (ha : smallRow a (exp (b^5))) (hv : Visible U.W a)
    {f : Pt I.n → ℝ} (hf : Affine f) :
    ‖cavg I.sites (fun i => character a (value U.C i) * wave (f i))‖ ≤ exp (-(b^9)) := by
  obtain ⟨L,hL,hl,hr⟩ := h.ok
  obtain ⟨c,v,rfl⟩ := hf
  let P := combine U.C a
  let Q : Quad I.n := ⟨P.c+c,P.l+v,P.q⟩
  have hq (i : Pt I.n) :
      character a (value U.C i) * wave (form c v i) = wave (Q.eval i) := by
    change wave (rowValue a (fun j => (U.C j).eval i)) * _ = _
    rw [← combine_eval,← wave.add]
    congr 1
    change P.eval i + form c v i = _
    simp only [Q,Quad.eval,form,Pi.add_apply,add_mul,sum_add_distrib]
    ring
  simp_rw [hq]
  have hb : 1 ≤ b := by linarith only [h.large]
  have h₁ := le_self_pow₀ hb (by decide : (3:ℕ) ≠ 0)
  have h₂ := (pow_le_pow_right₀ hb (by decide : 3 ≤ 18)).trans hL
  have h₃ := (pow_le_pow_right₀ hb (by decide : 5 ≤ 18)).trans hL
  have h₄ : I.Long ((b^3)^10) := fun i =>
    (pow_le_pow_left₀ (by positivity) h₂ _).trans (hl i)
  by_contra! hu
  rw [show (9:ℕ) = 3*3 from rfl,pow_mul] at hu
  obtain ⟨q,A,hA⟩ := quadratic_bias (h.large.trans h₁) (h.dim.trans h₁) h₄ (Q:=Q) hu.le
  have he : exp ((b^3)^6) ≤ exp L := exp_monotone (by rw [← pow_mul]; exact hL)
  refine hr.test a (fun i => (ha i).trans (exp_monotone h₃)) hv
    ⟨q,hA.pos,hA.bound.trans he,?_⟩
  intro i j hij
  have he' : DK.upper Q i j = rowValue a (fun k => (U.C k).coeff i j) := by
    rw [DK.upper,ite_eq_left hij,← combine_coeff]
    rfl
  refine ⟨A i j,?_⟩
  rw [← he']
  exact (hA.close _ _).trans (div_le_div_of_nonneg_right he (by positivity))

end DM
end FourTerm
