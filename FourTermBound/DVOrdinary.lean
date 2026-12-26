module

public import FourTermBound.DVProjection
public import FourTermBound.DVGeometric

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DK
open Grid Smoothing
variable {I : Box} {x y : Pt I.n} {p : ℕ} {q : ℤ} {Q : Quad I.n} {R ε : ℝ}

def LinearApprox (I : Box) (Q : Quad I.n) (R : ℝ) (p : ℕ) : Prop :=
  ∀ i, ∃ b : ℤ, |Q.l i - (b:ℝ)/p| ≤ R / I.H i

def bias (I : Box) (Q : Quad I.n) := ‖cavg I.sites (fun x => wave (Q.eval x))‖

/-- Ordinary quadratic inverse estimate used in §1 of DK, including the
linear coefficients and a common denominator for both degrees. -/
def Ordinary (C : ℕ) : Prop :=
  ∀ (B : ℝ) (I : Box) (Q : Quad I.n), (C:ℝ) ≤ B → (I.n:ℝ) ≤ B → I.Long (B^10) →
    exp (-(B^3)) ≤ bias I Q →
    ∃ (p : ℕ) (A : Fin I.n → Pt I.n),
      Approx I Q (exp (B^7)) p A ∧ LinearApprox I Q (exp (B^7)) p

lemma LinearApprox.change (h : LinearApprox I Q R p) (hp : 0 < p) (hq : q ≠ 0)
    (hr : Matches (p*q.natAbs) x y)
    (hd : ∀ i, |(x i:ℝ)-y i| ≤ ε*I.H i) :
    ∃ z : ℤ, |(linearForm Q.l x - linearForm Q.l y)/q-z| ≤ I.n*(R*ε) := by
  have he (i : Fin I.n) : ∃ u : ℤ, |Q.l i*((x i:ℝ)-y i)/q-u| ≤ R*ε := by
    obtain ⟨b,hb⟩ := h i
    have ha := hr i
    rw [Nat.cast_mul,Int.natCast_natAbs] at ha
    have hz : (p:ℤ)*q ∣ x i-y i :=
      dvd_trans (mul_dvd_mul_left _ ((dvd_abs q q).mpr (dvd_refl _))) ha
    obtain ⟨a,ha⟩ := hz
    have ha' : (x i:ℝ)-y i = (p:ℝ)*q*a := by exact_mod_cast ha
    have hq' : (q:ℝ) ≠ 0 := by exact_mod_cast hq
    have hi : 0 < (I.H i:ℝ) := by exact_mod_cast I.pos i
    refine ⟨b*a,?_⟩
    have e : (b:ℝ)/p*((x i:ℝ)-y i)/q = b*a := by rw [ha']; field_simp
    rw [Int.cast_mul,← e,← sub_div,← sub_mul,abs_div,abs_mul]
    apply le_trans (div_le_self (by positivity)
      (by exact_mod_cast Int.one_le_abs hq : 1 ≤ |(q:ℝ)|))
    apply le_trans (mul_le_mul hb (hd i) (abs_nonneg _) ((abs_nonneg _).trans hb))
    exact le_of_eq (by field_simp)
  choose a ha using he
  refine ⟨∑ i, a i,?_⟩
  have h₁ := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s:=univ) (fun i _ => ha i))
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at h₁
  simpa only [linearForm,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Int.cast_sum,div_eq_mul_inv,
    mul_sub,sum_mul,sub_mul,sum_sub_distrib] using h₁

end DK
end FourTerm
