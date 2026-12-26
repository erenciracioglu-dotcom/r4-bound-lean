module

public import FourTermBound.DVDMSite
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DM
open Grid Local Fourier
variable {I : Box} {d n q : ℕ} {U : Fiber I d} {b : ℝ}

def quotient (q : ℕ) (v : Vec n) : Vec n := fun j => v j / q

open DK in
theorem site_quotient (h : Quality U (b^2)) (hb : 100 ≤ b) (hn : (I.n:ℝ) ≤ b)
    (hp : 0 < q) (hs : (q:ℝ) ≤ exp b) {a : Pt d}
    (ha : smallRow a (exp (b^5))) (hv : Visible U.W a)
    {f : Pt I.n → ℝ} (hf : Affine f) :
    ‖cavg I.sites (fun i => character a (quotient q (value U.C i)) * wave (f i))‖ ≤
      exp (-(b^9)) := by
  obtain ⟨L,hL,hl,hr⟩ := h.ok
  obtain ⟨c,v,rfl⟩ := hf
  let P := combine U.C a
  let Q : Quad I.n := ⟨P.c/q+c,fun i => P.l i/q+v i,fun i j => P.q i j/q⟩
  have he (i : Pt I.n) :
      character a (quotient q (value U.C i)) * wave (form c v i) = wave (Q.eval i) := by
    have hq : rowValue a (quotient q (value U.C i)) = P.eval i/q := by
      unfold P
      rw [combine_eval]
      simp only [rowValue,quotient,value,← mul_div_assoc,← Finset.sum_div]
    rw [character,hq,← wave.add]
    congr 1
    simp only [Q,Quad.eval,form,add_mul,sum_add_distrib,div_mul_eq_mul_div,← Finset.sum_div]
    ring
  simp_rw [he]
  have h₀ : 1 ≤ b := by linarith only [hb]
  rw [← pow_mul] at hL
  have h₁ := le_self_pow₀ h₀ (by decide : (3:ℕ) ≠ 0)
  have h₂ := (pow_le_pow_right₀ h₀ (by decide : 3 ≤ 2*18)).trans hL
  have h₃ := (pow_le_pow_right₀ h₀ (by decide : 5 ≤ 2*18)).trans hL
  have h₄ : I.Long ((b^3)^10) := fun i =>
    (pow_le_pow_left₀ (by positivity) h₂ _).trans (hl i)
  by_contra! hu
  rw [show (9:ℕ) = 3*3 from rfl,pow_mul] at hu
  obtain ⟨m,A,hA⟩ := quadratic_bias (hb.trans h₁) (hn.trans h₁) h₄ (Q:=Q) hu.le
  have he' : exp ((b^3)^6) ≤ exp L :=
    exp_monotone (by rw [← pow_mul];exact (pow_le_pow_right₀ h₀ (by decide)).trans hL)
  have hq : (q:ℝ)*exp ((b^3)^6) ≤ exp L := by
    apply (mul_le_mul_of_nonneg_right hs (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp,← pow_mul]
    linarith only [hL,le_self_pow₀ h₀ (by decide : (3*6:ℕ) ≠ 0),
      power_step hb (by decide : 3*6 < 2*18),h₀]
  refine hr.test a (fun i => (ha i).trans (exp_monotone h₃)) hv
    ⟨m,hA.pos,hA.bound.trans he',?_⟩
  intro i j hij
  have hw : (q:ℝ) * DK.upper Q i j = rowValue a (fun k => (U.C k).coeff i j) := by
    rw [DK.upper,ite_eq_left hij,← combine_coeff]
    change (q:ℝ) * Q.coeff i j = P.coeff i j
    have hz : (q:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
    simp only [Quad.coeff,Q]
    split <;> field_simp
  refine ⟨q*A i j,?_⟩
  rw [← hw,Int.cast_mul,Int.cast_natCast,mul_div_assoc,← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  apply (mul_le_mul_of_nonneg_left (hA.close i j) (Nat.cast_nonneg _)).trans
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hq (by positivity)

end DM
end FourTerm
