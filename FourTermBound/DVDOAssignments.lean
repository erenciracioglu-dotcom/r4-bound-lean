module

public import FourTermBound.DVDOLattices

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

lemma image_cost {α : Type} [Fintype α] {G : AddSubgroup (α → ℤ)}
    (h : passes D hj b x) (hg : Covers G (modulus x)) (hn : Fintype.card α ≤ 7) :
    0 < G.index ∧ (G.index:ℝ) ≤ exp (14*b^4) := by
  have hm := modulus_pos h
  refine ⟨hg.finite hm,?_⟩
  have he := (Nat.le_of_dvd (pow_pos hm _) hg.index_dvd).trans (Nat.pow_le_pow_right hm hn)
  apply (Nat.cast_le.mpr he).trans
  rw [Nat.cast_pow]
  apply (pow_le_pow_left₀ (Nat.cast_nonneg _) (modulus_cap h) _).trans
  rw [← exp_nat_mul]
  norm_num
  linarith only

lemma index_cost (h : passes D hj b x) (y : ActualTable A j) :
    0 < (linear (rows (combine x y))).range.index ∧
    ((linear (rows (combine x y))).range.index:ℝ) ≤ exp (14*b^4) ∧
    0 < (square (rows (combine x y))).range.index ∧
    ((square (rows (combine x y))).range.index:ℝ) ≤ exp (14*b^4) := by
  obtain ⟨hl,hs⟩ := covers h y
  have he := image_cost h hl (by rw [Fintype.card_option,Fintype.card_fin];omega)
  exact ⟨he.1,he.2,image_cost h hs (by rw [pos_card hj]; interval_cases j <;> decide)⟩

def longExtra (A : Chart p w U) (i : Fin 32) : Fin A.longs :=
  Fin.castAdd (DS.rest p A.a) (Fin.natAdd I.n i)

lemma long_cover (h : passes D hj b x) :
    Covers (square (rows x)).range (modulus x) := by
  have he : select (rows x) (longExtra A) = extraPart x := by
    funext i t
    change x (longExtra A t) i =
      Fin.append x (0 : ActualTable A j) (Fin.castAdd A.actual (longExtra A t)) i
    rw [Fin.append_left]
  have hf : Full (select (rows x) (longExtra A)) := by rw [he]; exact h.2.1
  have hc := (subset_cover hf).2.2.2
  rw [he] at hc
  exact hc

theorem long_index (h : passes D hj b x) :
    0 < (square (rows x)).range.index ∧
      ((square (rows x)).range.index:ℝ) ≤ exp (14*b^4) :=
  image_cost h (long_cover h) (by rw [pos_card hj]; interval_cases j <;> decide)

def assigned (call : Call p C δ w t I f U) (V : Progressions A.total)
    (g : Face j → Pt I.n → ℂ) (Φ : Table A.total j → A.Coeff → ℝ)
    (x : LongTable A j) (m : Assign A j (modulus x)) :=
  cavg (cubes j (actual (A:=A) V)) fun y =>
    if pattern x y = m then model call (rows (combine x y)) g (Φ (combine x y)) else 0

lemma split_inner (x : LongTable A j) [NeZero (modulus x)] :
    inner call V g Φ x = ∑ m, assigned call V g Φ x m := by
  simp only [inner,assigned,cavg,div_eq_mul_inv,← sum_mul]
  rw [sum_comm (s:=univ)]
  simp

end LiftLaw
end DN
end FourTerm
