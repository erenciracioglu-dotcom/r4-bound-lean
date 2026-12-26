module

public import FourTermBound.DVSpatialLinear

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


open Grid Smoothing
namespace DQ
variable {n j M : ℕ} {V : Fin j → Pt n}

def Onto (V : Fin j → Pt n) (M : ℕ) := ∀ y, ∃ x, Matches M (linear V x) y

lemma Onto.prod {a b : ℕ} (ha : Onto V a) (hb : Onto V b) : Onto V (a*b) := by
  intro y
  obtain ⟨x,hx⟩ := ha y
  obtain ⟨t,ht⟩ := match_point hx.symm
  obtain ⟨z,hz⟩ := hb t
  refine ⟨x+times a z,?_⟩
  rw [linear_add,times_linear,← ht]
  exact (Matches.same _ _).add hz.mul

theorem lift_onto (hm : 0 < M)
    (h : ∀ p : ℕ, p.Prime → p ∣ M → Onto V p) : Onto V M := by
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    by_cases h₁ : M = 1
    · subst M
      exact fun y => ⟨0,fun _ => by simp⟩
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h₁
    have ht := Nat.div_dvd_of_dvd hd
    have hh := ih (M/p) (Nat.div_lt_self hm hp.one_lt)
      (Nat.div_pos (Nat.le_of_dvd hm hd) hp.pos) (fun q hq hqd => h q hq (hqd.trans ht))
    simpa only [Nat.mul_div_cancel' hd] using (h p hp hd).prod hh

theorem right_inverse (h : Onto V M) :
    ∃ T : Fin n → Pt j, ∀ y, Matches M (linear V (linear T y)) y := by
  choose t ht using fun l : Fin j => h (fun i => if i = l then 1 else 0)
  refine ⟨fun i l => t l i,fun y r => ?_⟩
  have he : linear V (linear (fun i l => t l i) y) r =
      ∑ l, linear V (t l) r * y l := by
    simp only [linear,mul_sum,sum_mul,mul_assoc]
    rw [sum_comm]
  rw [he]
  have hh := mod_sum (q:=M) (fun l => mod_mul (ht l r)
    (show (M:ℤ) ∣ y l - y l by simp))
  simpa only [ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true] using hh

end DQ
end FourTerm
