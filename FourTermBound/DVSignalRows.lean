module

public import FourTermBound.DVShiftRemoval

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Signal
open Grid DJ Shifts
variable {n k d : ℕ} {β : Type} {s : Finset β} {F : Test d k}
  {a : β → ℝ} {X : β → Vec d} {Z : β → Vec k} {z : Vec k}
  {b r ε δ η : ℝ}

variable (D : DJ.Expansion F b)


def nullspace (u : Finset (Pt k)) : AddSubgroup (Vec k) where
  carrier := {x | ∀ j ∈ u, rowValue j x = 0}
  zero_mem' := fun j _ => by simp [rowValue]
  add_mem' {x y} hx hy j hj := by rw [char_add,hx j hj,hy j hj,zero_add]
  neg_mem' {x} hx j hj := by
    have he := char_add j x (-x)
    rw [hx j hj,zero_add,add_neg_cancel] at he
    exact he.symm.trans (by simp [rowValue])

def amplitude (a : β → ℝ) (X : β → Vec d) (Z : β → Vec k) (u : Pt k) (i : β) :=
  (a i:ℂ) * (D.T u (X i) * wave (rowValue u (Z i)))

def active (s : Finset β) (a : β → ℝ) (X : β → Vec d) (Z : β → Vec k) (δ : ℝ) :=
  visible s D.rows (amplitude D a X Z) δ

def effect (F : Test d k) (a : β → ℝ) (X : β → Vec d) (Z : β → Vec k) (i : β) (v : Vec k) :=
  a i * F.F (X i) (Z i + v)

lemma effect_cap (ha : ∀ i ∈ s, |a i| ≤ 1) (F : Test d k) (X : β → Vec d) (Z : β → Vec k)
    (i : β) (hi : i ∈ s) (v : Vec k) : |effect F a X Z i v| ≤ 1 := by
  obtain ⟨hl,hu⟩ := F.cap (X i) (Z i+v)
  rw [effect,abs_mul,abs_of_nonneg hl]
  exact (mul_le_of_le_one_left hl (ha i hi)).trans hu

lemma expansion (ha : ∀ i ∈ s, |a i| ≤ 1) (X : β → Vec d) (Z : β → Vec k)
    (H : AddSubgroup (Vec k)) :
    represents s D.rows (fun i (x : H) => effect F a X Z i x)
      (amplitude D a X Z) (fun j x => wave (rowValue j (x:Vec k))) (exp (-(b^4))) := by
  intro i hi x
  have he := D.approx (X i) (Z i+x)
  have h : ‖(a i:ℂ) * ((F.F (X i) (Z i+x):ℂ) -
      ∑ u ∈ D.rows, D.T u (X i) * wave (rowValue u (Z i+x)))‖ ≤ exp (-(b^4)) := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ha i hi)).trans he
  simpa only [effect,Complex.ofReal_mul,amplitude,mul_sub,mul_sum,char_add,wave.add,mul_assoc] using h

end Signal
end FourTerm
