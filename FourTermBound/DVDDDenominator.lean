module

public import FourTermBound.DVDDInverse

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

variable {F : Bi (Twin m d)} {A : Line m d} {q' : ℕ}

open Matrix
namespace Volume
variable {W : Fin (m+d) → Twin m d} {v : Twin m d} {i j : Fin (m+d)}
  {ω : Vec (m+d)}

lemma Whole.cofactor (h : Whole W) (x : Pt m) (p : Pt d) (i) :
    ∃ a : ℤ, co W (lattice x p) i = a := by
  rw [co_at]
  exact (h.update i x p).vol_int

lemma Whole.denominator (h : Whole W) (hv : vol W ≠ 0) (hc : |vol W| ≤ exp L) :
    ∃ a : ℕ, 0 < a ∧ (a:ℝ) ≤ exp (L+L) ∧
      ∀ x p, ∃ z, (a:ℝ) • coordinates W (lattice x p) = asReal z := by
  obtain ⟨v,he⟩ := h.vol_int
  have hh : ((v.natAbs^2:ℕ):ℝ) = vol W ^ 2 := by simp [he]
  have h₀ : 0 < ((v.natAbs^2:ℕ):ℝ) := by rw [hh]; positivity
  refine ⟨v.natAbs^2,by exact_mod_cast h₀,?_,fun x p => ?_⟩
  · rw [hh,← sq_abs,sq,exp_add]
    exact mul_self_le_mul_self (abs_nonneg _) hc
  choose z hz using h.cofactor x p
  refine ⟨fun i => v*z i,funext fun i => ?_⟩
  simp only [hh,Pi.smul_apply,smul_eq_mul,coordinates_at,asReal,Int.cast_mul,← he,← hz]
  field_simp

end Volume

end DD
end FourTerm
