module

public import FourTermBound.DVDOParts

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DN
variable {p d C : ℕ} {w t c δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

variable {n a l m : ℕ} {b : ℝ}

open DT

variable {A : Chart p w U}

namespace LiftLaw
open Cubes Cubes.Count FiberSum FiberSum.Split Matrix
variable (call : Call p C δ w t I f U) {j : ℕ}
  {D : Products p A.a (DS.rest p A.a)} {hj : j ≤ 3} {X : Table A.total j}
  {x : LongTable A j} {y : ActualTable A j} {V : Progressions A.total}

variable {Z Z' : Table I.n j} {r : ℝ}

variable {q : ℕ} {e : Assign A j q} {m₀ : Assign A j (modulus x)}
  {Φ : Table A.total j → A.Coeff → ℝ} {g : Face j → Pt I.n → ℂ}

variable {y₀ : ActualTable A j}


variable {i : Fin A.a} {Y : ℝ}

variable {L L' : Vec A.a}

include call in
lemma product_exp (A : Chart p w U) (hb : B p ≤ b) (hj : j ≤ 3) :
    exp (Fintype.card (Part A j)*b^13) ≤ exp (b^15) := by
  rw [exp_le_exp]
  apply (mul_le_mul_of_nonneg_right (parts_count call A hb hj)
    (pow_nonneg (by linarith only [hb,A.big]) 13)).trans_eq
  ring

include call in
lemma assembled_cap (hb : B p ≤ b) (hj : j ≤ 3) (hμ : exp (-(b^6)) ≤ A.μ)
    (hl : ∀ i, |L i| ≤ exp (b^10)) (Z : Table I.n j) :
    |assembled A Z L| ≤ exp (b^20) := by
  apply (FiberSum.cost (u:=univ) (fun i _ => pieces_cap hb hj hμ hl Z i)).trans
  rw [card_univ]
  exact (product_exp call A hb hj).trans (increase (A.big.trans hb) (by decide : 15 ≤ 20))

include call in
lemma assembled_move (hb : B p ≤ b) (hj : j ≤ 3) (hμ : exp (-(b^6)) ≤ A.μ)
    (hl : ∀ i, |L i| ≤ exp (b^10)) (hl' : ∀ i, |L' i| ≤ exp (b^10))
    (hr : 0 ≤ r) (he : ∀ i, |pieces A Z L i - pieces A Z' L' i| ≤ exp (b^13)*r) :
    |assembled A Z L-assembled A Z' L'| ≤ exp (b^16)*r := by
  apply (FiberSum.prod_move (u:=univ) hr (fun i _ => pieces_cap hb hj hμ hl Z i)
    (fun i _ => pieces_cap hb hj hμ hl' Z' i) (fun i _ => he i)).trans
  rw [card_univ]
  apply mul_le_mul_of_nonneg_right _ hr
  have hd : (Fintype.card (Part A j):ℝ) ≤ exp (b^2) :=
    (parts_count call A hb hj).trans (by linarith only [add_one_le_exp (b^2)])
  exact (mul_le_mul hd (product_exp call A hb hj) (exp_pos _).le (exp_pos _).le).trans
    (two_cost (A.big.trans hb) (by decide) (by decide))

include call in
lemma assembled_close (hb : B p ≤ b) (hj : j ≤ 3) (hμ : exp (-(b^6)) ≤ A.μ)
    (hl : ∀ i, |L i| ≤ exp (b^10)) (hl' : ∀ i, |L' i| ≤ exp (b^10)) (Z : Table I.n j)
    (he : ∀ i, |L i - L' i| ≤ exp (-(b^80))) :
    |assembled A Z L-assembled A Z L'| ≤ exp (-(b^60)) := by
  apply le_trans (b:=exp (b^16)*exp (-(b^80)))
  · apply assembled_move call hb hj hμ hl hl' (exp_pos _).le
    rintro (_|v|o|i)
    · simp [pieces]; positivity
    · simp [pieces]; positivity
    · simp [pieces]; positivity
    exact (he i).trans (le_mul_of_one_le_left (exp_pos _).le
      (one_le_exp (pow_nonneg (by linarith only [A.big,hb]) 13)))
  rw [← exp_add,exp_le_exp]
  linarith only [power_step (A.big.trans hb) (by decide : 60 < 80),
    pow_le_pow_right₀ (by linarith only [hb,A.big] : 1 ≤ b) (by decide : 16 ≤ 60),
    show 0 ≤ b^60 by positivity]

include call in
lemma assembled_lip (hb : B p ≤ b) (hj : j ≤ 3) (hμ : exp (-(b^6)) ≤ A.μ)
    (hl : ∀ i, |L i| ≤ exp (b^10)) (hl' : ∀ i, |L' i| ≤ exp (b^10))
    (hz : Z ∈ siteCubes I j) (hn : Near A Z) (hz' : Z' ∈ siteCubes I j) (hn' : Near A Z')
    (hr : 0 ≤ r) (hm : Move A Z Z' r) (he : ∀ i, |L i-L' i| ≤ exp (b^13)*r) :
    |assembled A Z L-assembled A Z' L'| ≤ exp (b^30)*r := by
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (increase (A.big.trans hb) (by decide : 16 ≤ 30)) hr)
  apply assembled_move call hb hj hμ hl hl' hr
  rintro (_|v|o|i)
  · simp [pieces]; positivity
  · apply (cut_move hm v).trans
    apply mul_le_mul_of_nonneg_right _ hr
    linarith only [add_one_le_exp (b^13),A.big,hb,le_self_pow₀
      (by linarith only [A.big,hb] : 1 ≤ b) (by decide : (13:ℕ) ≠ 0)]
  · exact omitted_mass_lip hb hj hz hn hz' hn' hr hm o
  exact he i

end LiftLaw
end DN
end FourTerm
