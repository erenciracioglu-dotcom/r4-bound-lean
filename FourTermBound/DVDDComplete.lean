module

public import FourTermBound.DVDDReplace

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing
namespace DD
variable {d k m n f q D N : ℕ} {b r L B : ℝ} {I J : Box} {u : Pt k}
  {x y : Vec d} {G : Law d 1} {T : Vec d → ℂ}

open DH DI.Sample
variable {X : Line J.n d} {Z : Pt J.n → ℝ} {φ : Vec d → ℂ}

open Matrix
namespace Volume
variable {W : Fin (J.n+d) → Twin J.n d} {v : Twin J.n d} {i j : Fin (J.n+d)}
  {ω : Vec (J.n+d)} {s : ℝ}

variable {S : Finset (Fin (J.n+d))} {K : ℝ}

lemma widths_insert {ω : Vec n} {i : Fin n} {S : Finset (Fin n)} :
    widths ω (insert i S) = Function.update (widths ω S) i 1 := by
  ext j
  by_cases h : j = i <;> simp [h,widths]

theorem Family.replace (h : Family J X W ω) (hk : 0 ≤ K)
    (hc : exp (((J.n+d:ℕ):ℝ)*K)*charge J d ω ≤ exp L)
    (hl : ∀ j, exp (L+K) < J.H j) (hs : ∀ i ∈ S, exp (-K) ≤ ω i) :
    ∃ Y, Family J X Y (widths ω S) ∧ (∀ i ∉ S, Y i = W i) ∧
      (∀ i ∈ S, ∃ k : Fin d, Y i = unit J.n k) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨W,?_,fun _ _ => rfl,by simp⟩
    rw [show widths ω ∅ = ω by ext; simp [widths]]
    exact h
  | @insert i S hi ih =>
    have hh : ∀ i ∈ S, exp (-K) ≤ ω i := fun j hj => hs j (mem_insert_of_mem hj)
    obtain ⟨Y,hY,h₁,h₂⟩ := ih hh
    have h₃ := hs i (mem_insert_self _ _)
    have ha (j) : charge J d (widths ω S) < widths ω S i * J.H j := by
      apply ((charge_bound h hk hh).trans hc).trans_lt
      rw [widths,ite_eq_right hi]
      apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg _))
      have ht := mul_lt_mul_of_pos_left (hl j) (exp_pos (-K))
      rwa [← exp_add,show -K+(L+K)=L by ring] at ht
    obtain ⟨k,hk'⟩ := hY.swap i ha
    refine ⟨Function.update Y i (unit J.n k),?_,?_,?_⟩
    · rw [widths_insert]
      exact hk'
    · intro j hj
      simp only [mem_insert,not_or] at hj
      rw [Function.update_of_ne hj.1]
      exact h₁ j hj.2
    intro j hj
    by_cases e : j = i
    · subst j
      exact ⟨k,Function.update_self _ _ _⟩
    rw [Function.update_of_ne e]
    exact h₂ j ((mem_insert.mp hj).resolve_left e)

end Volume

end DD
end FourTerm
