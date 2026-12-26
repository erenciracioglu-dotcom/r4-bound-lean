module

public import FourTermBound.DVPhasePair

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace Phase
variable {n k m d q : ℕ} {J : Box} {V : Progressions J.n} {b c L r : ℝ}
  {f : Pt J.n → ℝ} {a : Vec J.n} {i : Fin J.n}

variable {F : Test d k} {x y : Signal.Pair d k} {R H : ℝ}

def InRange (x : Signal.Pair d k) (R : ℝ) :=
  Bounded x.1 (exp R) ∧ Bounded x.2 (exp R)

lemma InRange.expand (h : InRange x R) (he : R ≤ H) : InRange x H :=
  ⟨fun i => (h.1 i).trans (exp_monotone he),fun j => (h.2 j).trans (exp_monotone he)⟩

lemma cross_growth (hf : Data F b) (h : b ≤ R) (hx : InRange x R) (hy : InRange y R) :
    Bounded (F.G.cross x.1 y.1) (exp (5*R)) := by
  intro i
  apply (Signal.bound_cross hf (exp_pos _).le (exp_pos _).le hx.1 hy.1 i).trans
  have hb : b ≤ exp R := by linarith only [h,add_one_le_exp R]
  have hh : b^2 ≤ exp R * exp R := by
    rw [sq]
    exact mul_self_le_mul_self (by linarith only [hf.large]) hb
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul hh (exp_monotone h)
      (exp_pos _).le (by positivity)) (exp_pos _).le) (exp_pos _).le).trans ?_
  simp only [← exp_add]
  exact le_of_eq (congrArg exp (by ring))

lemma growth (hf : Data F b) (h : b ≤ R) (hH : 8*R ≤ H)
    (hx : InRange x R) (hy : InRange y R) :
    Bounded (F.G.prod x y).1 (exp H/4) ∧ Bounded (F.G.prod x y).2 (exp H/4) := by
  have ht : 12*exp (5*R) ≤ exp H := by
    refine (mul_le_mul_of_nonneg_right
      (show 12 ≤ exp (3*R) by linarith only [hf.large,h,add_one_le_exp (3*R)])
      (exp_pos (5*R)).le).trans ?_
    rw [← exp_add,exp_le_exp]
    linarith only [hH]
  have he := exp_monotone (show R ≤ 5*R by linarith only [hf.large,h])
  constructor
  · intro i
    apply (abs_add_le _ _).trans
    linarith only [ht,he,hx.1 i,hy.1 i,exp_pos R]
  intro j
  change |x.2 j + y.2 j + F.G.cross x.1 y.1 j| ≤ _
  apply (abs_add_le _ _).trans
  apply (add_le_add_left (abs_add_le _ _) _).trans
  linarith only [ht,he,hx.2 j,hy.2 j,cross_growth hf h hx hy j]

end Phase
end FourTerm
