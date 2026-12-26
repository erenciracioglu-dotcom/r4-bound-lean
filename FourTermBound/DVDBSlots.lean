module

public import FourTermBound.DVDBFit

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

variable {ι : Type} [Fintype ι] {W : G → ℝ} {η ρ : ℝ}

def slots (a p : ℝ) := ⌈20000*a*p⌉₊
def allowance (n : ℕ) (p : ℝ) := exp (-20*p)/((n:ℝ)+1)

lemma allowance_bounds (hp : 1 ≤ p) (n : ℕ) :
    0 ≤ allowance n p ∧ allowance n p ≤ 1 ∧ (n:ℝ)*allowance n p ≤ exp (-20*p) := by
  unfold allowance
  refine ⟨by positivity,?_,?_⟩
  · exact (div_le_self (exp_pos _).le (le_add_of_nonneg_left (Nat.cast_nonneg _))).trans
      (exp_le_one_iff.mpr (by linarith only [hp]))
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [exp_pos (-20*p)]

omit [Fintype G] in
lemma fill (hd : size Γ ≤ 20000*a*p) :
    ∃ v : Fin (slots a p) → CharG G, (∀ i, v i ∈ Γ ∨ v i = 1) ∧
      ∀ χ ∈ Γ, ∃ i, v i = χ := by
  let v := fun i : Fin (slots a p) =>
    if h : i.val < Γ.card then entry Γ ⟨i.val,h⟩ else 1
  refine ⟨v,fun i => ?_,fun χ hc => ?_⟩
  · unfold v
    split
    · exact Or.inl (entry_mem _)
    exact Or.inr rfl
  have hh : Γ.card ≤ slots a p := Nat.cast_le (α:=ℝ) |>.mp (hd.trans (Nat.le_ceil _))
  obtain ⟨j,hj⟩ := entry_onto χ hc
  refine ⟨⟨j.val,lt_of_lt_of_le j.isLt hh⟩,?_⟩
  simpa only [v,dite_eq_left j.isLt] using hj

lemma positive_factor {u : Fin n → ℝ} (hu : ∀ j, 0 ≤ u j)
    (hp : 0 < ∏ j, u j) (i : Fin n) : 0 < u i := by
  exact (hu i).lt_of_ne (fun e => hp.ne' (prod_eq_zero (mem_univ i) e.symm))
end DB
end FourTerm
