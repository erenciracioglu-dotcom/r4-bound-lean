module

public import FourTermBound.DVDBChang
public import FourTermBound.DVCZFine

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DB
open CZ ShiftRoth DC Grid
open scoped ComplexConjugate
set_option exponentiation.threshold 4096
variable {G : Type} [Fintype G] [AddCommGroup G]
variable {Γ Λ : Finset (CharG G)} {a L b r u w K p v t ε : ℝ}
variable {A C U P Z : Finset G} {m n : ℕ}
variable {x y h : G}
variable {φ : Vec m → ℝ} {γ : G → Vec m} {χ : CharG G} {T f g : G → ℝ}

variable {d : G → ℝ} {Ω : Finset (CharG G)}

variable {H ρ : ℝ}

def precision (a p : ℝ) := exp (-60000*a*p)

omit [Fintype G] in
lemma span_size (ha : 10^6 ≤ a) (hp : 1 ≤ p) (hl : size Λ ≤ 20000*a*p) :
    1+size Λ ≤ exp (20000*a*p) ∧ 1 ≤ a*p ∧ p ≤ a*p := by
  have h₁ := le_mul_of_one_le_left (show 0 ≤ p by linarith only [hp])
    (show 1 ≤ a by linarith only [ha])
  exact ⟨by linarith only [hl,add_one_le_exp (20000*a*p)],hp.trans h₁,h₁⟩

omit [Fintype G] in
lemma fine_size (ha : 10^6 ≤ a) (hp : 1 ≤ p) (hl : size Λ ≤ 20000*a*p) :
    4*(100/exp (-20*p)+1)*(size Λ+1) ≤ exp (30000*a*p) := by
  obtain ⟨h₁,h₂,h₃⟩ := span_size ha hp hl
  have he : 1 ≤ exp (20*p) := one_le_exp_iff.mpr (by linarith only [hp])
  have hm : 4*(100/exp (-20*p)+1) ≤ exp (500*a*p)*exp (20*p) := by
    rw [show -20*p = -(20*p) by ring,exp_neg,div_inv_eq_mul]
    linarith only [he,mul_le_mul_of_nonneg_right (show 404 ≤ exp (500*a*p) by
      linarith only [add_one_le_exp (500*a*p),h₂]) (exp_pos (20*p)).le]
  rw [add_comm (size Λ)]
  apply le_trans (mul_le_mul hm h₁ (by have := size_nonneg Λ; positivity) (by positivity))
  rw [← exp_add,← exp_add]
  exact exp_monotone (by linarith only [h₂,h₃])

lemma fine_choice (ha : 10^6 ≤ a) (hp : 1 ≤ p) (hl : size Λ ≤ 20000*a*p) :
    ∃ r : ℝ, Fine Λ r (exp (30000*a*p)) (exp (-20*p)) ∧
      precision a p ≤ r/exp (30000*a*p) ∧ (1+size Λ)*r ≤ exp (-300*a*p) := by
  obtain ⟨h₁,h₂,_⟩ := span_size ha hp hl
  obtain ⟨r,h₃,h₄,hr⟩ := fine Λ (exp_pos (-21000*a*p))
    (exp_le_one_iff.mpr (by linarith only [h₂])) (exp_pos _) (exp_pos _) (fine_size ha hp hl)
  refine ⟨r,hr,?_,?_⟩
  · rw [precision,le_div_iff₀ (exp_pos _)]
    apply le_trans _ h₃
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    apply le_trans (mul_le_mul_of_nonneg_left (show 2 ≤ exp (a*p) by
      linarith only [h₂,add_one_le_exp (a*p)]) (by positivity))
    rw [← exp_add,← exp_add]
    exact exp_monotone (by linarith only [h₂])
  apply le_trans (mul_le_mul h₁ h₄ hr.pos.le (exp_pos _).le)
  rw [← exp_add]
  exact exp_monotone (by linarith only [h₂])
end DB
end FourTerm
