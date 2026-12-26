module

public import FourTermBound.DVDDDefect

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

variable {F : Bi (Twin J.n d)} {U : Submodule ℝ (Twin J.n d)} {C : ℝ}

variable {V : Submodule ℝ (Twin J.n d)} {P : Bi (Twin J.n d)} {s t : ℝ}
  {z w : Twin J.n d}

lemma Approximation.slow (h : Approximation J X U P F q L)
    (hp : Polar G X Z P) (E : Sections J X V B) (hle : V ≤ U) (hb : 0 ≤ B)
    (hC : L + (B+B) ≤ C) : Slow J C (error G F X E.S Z) := by
  intro y hy i
  have ht := Tube.section_at E.near hb hy
  have he := hle (E.second y)
  have hh := h.bound _ he _ he _ _ (exp_pos _).le (exp_pos _).le ht ht
  have hv : P (graph E.S y) (graph E.S y) / 2 =
      high Z y - G.cross (X y) (E.S y) 0 := hp.eval _ _
  have hi : i = 0 := Subsingleton.elim _ _
  rw [hi]
  change |high Z y - G.cross (X y) (E.S y) 0 - F (graph E.S y) (graph E.S y) / 2| ≤ _
  rw [← hv,← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply le_trans _ (exp_monotone hC)
  rw [exp_add,exp_add,← mul_assoc]
  linarith only [hh,abs_nonneg
    (P (graph E.S y) (graph E.S y) - F (graph E.S y) (graph E.S y))]

end DD
end FourTerm
