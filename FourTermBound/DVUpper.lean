module

public import FourTermBound.DVFrame
public import FourTermBound.DVForms

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DK
open Grid
variable {d n : ℕ} {I : Box}

def combine (C : Fin d → Quad n) (b : Pt d) : Quad n :=
  ⟨rowValue b (fun j => (C j).c),fun i => rowValue b (fun j => (C j).l i),
    fun i j => rowValue b (fun r => (C r).q i j)⟩

lemma combine_eval (C : Fin d → Quad n) (b : Pt d) (x : Pt n) :
    (combine C b).eval x = rowValue b (fun j => (C j).eval x) := by
  simp only [combine,Quad.eval,rowValue,mul_add,mul_sum,sum_add_distrib,sum_mul,← mul_assoc]
  congr 1
  · rw [sum_comm]
  · rw [sum_comm (f:=fun r i => ∑ j, (b r:ℝ)*(C r).q i j*x i*x j)]
    exact sum_congr rfl fun i _ => sum_comm

lemma combine_coeff (C : Fin d → Quad n) (b : Pt d) (i j : Fin n) :
    (combine C b).coeff i j = rowValue b (fun r => (C r).coeff i j) := by
  by_cases hi : i = j <;> simp [combine,Quad.coeff,hi,rowValue,mul_add,sum_add_distrib]

def upper (Q : Quad n) (i j : Fin n) : ℝ := if i ≤ j then Q.coeff i j else 0

def eval₂ (A : Fin n → Fin n → ℝ) (x : Pt n) :=
  ∑ i, ∑ j, A i j*x i*x j

lemma upper_eq (Q : Quad n) (x : Pt n) : eval₂ (upper Q) x = eval₂ Q.q x := by
  let L (i j : Fin n) := if j < i then Q.q i j * x i * x j else 0
  have h (i j : Fin n) : upper Q i j * x i * x j = Q.q i j * x i * x j - L i j + L j i := by
    rcases lt_trichotomy i j with h|h|h
    · simp only [upper,Quad.coeff,L,ite_eq_left h.le,ite_eq_right h.ne,ite_eq_left h,
        ite_eq_right (not_lt.mpr h.le)]
      ring
    · simp [h,L,upper,Quad.coeff]
    · simp [upper,L,not_le.mpr h,h,not_lt.mpr h.le]
  simp only [eval₂,h,sum_add_distrib,sum_sub_distrib]
  rw [sum_comm (f:=fun i j => L j i),sub_add_cancel]

lemma upper_eval (Q : Quad n) (x : Pt n) :
    Q.eval x = Q.c + linearForm Q.l x + eval₂ (upper Q) x := by
  rw [upper_eq]
  rfl

structure Approx (I : Box) (Q : Quad I.n) (R : ℝ) (q : ℕ) (A : Fin I.n → Pt I.n) : Prop where
  pos : 0 < q
  bound : (q:ℝ) ≤ R
  close : ∀ i j, |upper Q i j - (A i j:ℝ)/q| ≤ R/(I.H i * (I.H j:ℝ))

lemma extract_approx {U : Fiber I d} {b : Pt d} {R : ℝ} (hr : 0 ≤ R)
    (h : U.slow b R) : ∃ q A, Approx I (combine U.C b) R q A := by
  obtain ⟨q,hq,hq',ha⟩ := h
  have he (i j : Fin I.n) : ∃ a : ℤ,
      |upper (combine U.C b) i j - (a:ℝ)/q| ≤ R/(I.H i * (I.H j:ℝ)) := by
    by_cases hij : i ≤ j
    · simp only [upper,ite_eq_left hij,combine_coeff]
      exact ha i j hij
    · exact ⟨0,by simp only [upper,ite_eq_right hij,Int.cast_zero,zero_div,sub_zero,abs_zero]
                  positivity⟩
  choose A hA using he
  exact ⟨q,A,hq,hq',hA⟩

end DK
end FourTerm
