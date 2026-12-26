module

public import FourTermBound.DVDOFixed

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
open Cubes Cubes.Count
variable (H : LiftLaw A) (call : Call p C δ w t I f U) {j : ℕ}
  {X : Cubes.Data A.total j}
variable {g : Face j → Pt I.n → ℂ} {V : Progressions A.total}
  {D : Products p A.a (DS.rest p A.a)}
variable {r : ℝ} {Φ : Table A.total j → A.Coeff → ℝ}
variable {x : LongTable A j} {hj : j ≤ 3}

def extraPart (x : LongTable A j) := select (rows (combine x 0)) A.extra
def modulus (x : LongTable A j) := index (extraPart x)^2

lemma fixed_extra (x : LongTable A j) (y : ActualTable A j) :
    select (rows (combine x y)) A.extra = extraPart x := by
  funext i t
  exact congrFun (same_extra x y 0 t) i

lemma modulus_pos (h : passes D hj b x) : 0 < modulus x :=
  pow_pos (index_pos (X:=extraPart x) h.2.1) _

lemma modulus_cap (h : passes D hj b x) : (modulus x:ℝ) ≤ exp (2*b^4) := by
  have he : (index (extraPart x):ℝ) ≤ exp (b^4) := h.2.2.1
  rw [modulus,Nat.cast_pow,two_mul,exp_add,← sq]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) he 2

lemma covers (h : passes D hj b x) (y : ActualTable A j) :
    Covers (linear (rows (combine x y))).range (modulus x) ∧
    Covers (square (rows (combine x y))).range (modulus x) := by
  have hf : Full (select (rows (combine x y)) A.extra) := by
    rw [fixed_extra]
    exact h.2.1
  have hu := (subset_cover hf).2.2
  rw [fixed_extra] at hu
  exact hu

abbrev Assign (A : Chart p w U) (j q : ℕ) := Fin A.actual → Var j → ZMod q

def pattern (x : LongTable A j) (y : ActualTable A j) : Assign A j (modulus x) :=
  fun t i => y t i

lemma pattern_same {y z : ActualTable A j} (h : pattern x y = pattern x z) :
    Same (rows (combine x y)) (rows (combine x z)) (modulus x) := by
  intro i t
  unfold Chart.total at t
  cases t using Fin.addCases with
  | left t => simp [rows,combine,Fin.append_left]
  | right t =>
    simp only [rows,combine,Fin.append_right]
    exact congrFun (congrFun h t) i

theorem pattern_lattices (h : passes D hj b x) {y z : ActualTable A j}
    (he : pattern x y = pattern x z) :
    (linear (rows (combine x y))).range = (linear (rows (combine x z))).range ∧
    (square (rows (combine x y))).range = (square (rows (combine x z))).range := by
  apply Same.lattices (p:=A.extra)
  · rw [fixed_extra]
    exact pattern_same he
  · rw [fixed_extra,fixed_extra]
  rw [fixed_extra]
  exact h.2.1

include call in
theorem pattern_count (hb : B p ≤ b) (h : passes D hj b x) :
    (Nat.card (Assign A j (modulus x)):ℝ) ≤ exp (8*b^5) := by
  have hd : (A.actual:ℝ) ≤ b := (Nat.cast_le.mpr (show A.actual ≤ A.total by
    unfold Chart.total;omega)).trans ((A.parameters.dim call).trans hb)
  have hn : ((j+1:ℕ):ℝ) ≤ 4 := by exact_mod_cast (show j+1 ≤ 4 by omega)
  rw [Assign,Nat.card_fun,Nat.card_fun,Nat.card_zmod,Nat.card_eq_fintype_card (α:=Var j),
    Nat.card_eq_fintype_card (α:=Fin A.actual),Fintype.card_option,Fintype.card_fin,
    Fintype.card_fin,Nat.cast_pow,Nat.cast_pow]
  apply (pow_le_pow_left₀ (by positivity)
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (modulus_cap h) _) _).trans
  rw [← exp_nat_mul,← exp_nat_mul,exp_le_exp]
  have hp : 0 ≤ b := by linarith only [hb,A.big]
  apply (mul_le_mul hd (mul_le_mul_of_nonneg_right hn (by positivity)) (by positivity) hp).trans
  exact le_of_eq (by ring)

end LiftLaw
end DN
end FourTerm
