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

lemma from_generators (hU : VerticalGenerators U L) (hV : Short J X V B) (hle : V ≤ U)
    (h : ∀ (y : Pt d), vertical J.n (asReal y) ∈ U → Bounded (asReal y) (exp L) →
      ∀ t p, lattice t p ∈ V → Tube J X (lattice t p) (exp (-B)) →
        defect G F (asReal y) (lattice t p) = 0) : Restricted G F V := by
  intro y hy z hz
  apply sub_eq_zero.mp
  rw [← defect_at]
  let T := defect G F
  have hv := hU _ (hle hy)
  change y ∈ LinearMap.ker (T.flip z)
  refine (Submodule.span_le.mpr ?_) hv
  rintro _ ⟨hw,hb,w,rfl⟩
  change z ∈ LinearMap.ker (T (asReal w))
  refine (Submodule.span_le.mpr ?_) (hV hz)
  rintro _ ⟨hm,ht,t,p,rfl⟩
  exact h w hw hb t p hm ht

lemma tiny (hh : 3*L + 2 ≤ B) :
    exp L * exp L * exp (-B) + exp L * exp L * exp (-B) < exp (-L) := by
  rw [← mul_two,← exp_add,← exp_add]
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_left
    (by linarith only [add_one_le_exp 2] : 2 < exp 2) (exp_pos _))
  rw [← exp_add,exp_le_exp]
  linarith only [hh]

theorem Approximation.restrict (h : Approximation J X U P F q L)
    (hp : Polar G X Z P) (hg : LowLaw G L) (hU : VerticalGenerators U L)
    (hV : Short J X V B) (hle : V ≤ U) (hh : 3*L+2 ≤ B) :
    Restricted G F V := by
  apply from_generators hU hV hle
  intro y hy hb t p hm ht
  exact close_integer h.pos h.cost ((h.estimate hp hg hy hb (hle hm) ht).trans_lt (tiny hh))
    (h.integer.defect_int G y t p)

end DD
end FourTerm
