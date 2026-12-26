module

public import FourTermBound.DVDSSpatial

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Local MeasureTheory DT CX
attribute [local irreducible] K E B P T rank
namespace DS

variable {n p : ℕ}

namespace Plane
variable {V : Plane n}

lemma Controlled.live (h : Controlled p V) (i : Fin n) :
    ∃ j, 1 ≤ 2*(n:ℝ)*|V.A⁻¹ i j| := by
  obtain ⟨j,_,hj⟩ := exists_max_image univ (fun j => |V.A⁻¹ i j|) ⟨i,mem_univ _⟩
  have he : ∑ k, V.A⁻¹ i k * V.A k i = 1 := by
    rw [← Matrix.mul_apply,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.nonsingular)]
    simp
  have he' (k : Fin n) (hk : k ∈ univ) :
      |V.A⁻¹ i k * V.A k i| ≤ |V.A⁻¹ i j| * 2 := by
    rw [abs_mul]
    exact mul_le_mul (hj k hk) (h.small _ _) (abs_nonneg _) (abs_nonneg _)
  have ht := (abs_sum_le_sum_abs _ _).trans (sum_le_sum he')
  rw [he,abs_one,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
  exact ⟨j,ht.trans (le_of_eq (by ring))⟩

def Controlled.walls (h : Controlled p V) (w : Vec 32) : Walls n (B p) where
  h := n+n
  size := by omega
  row := Fin.append (fun j => V.A⁻¹ j) (fun j => -V.A⁻¹ j)
  c := Fin.append (V.offset w) (fun j => 1-V.offset w j)
  norm := by
    intro j
    cases j using Fin.addCases with
    | left j => simpa only [Fin.append_left] using h.inverse j
    | right j => simpa only [Fin.append_right,Pi.neg_apply,abs_neg] using h.inverse j
  live := by
    intro j
    cases j using Fin.addCases with
    | left j => simpa only [Fin.append_left] using h.live j
    | right j => simpa only [Fin.append_right,Pi.neg_apply,abs_neg] using h.live j

lemma upper_wall (x y : Vec n) (c : ℝ) :
    height (-x) (1-c) y = 1-height x c y := by
  simp only [height,Pi.neg_apply,neg_mul,sum_neg_distrib]
  ring

lemma Controlled.valid (h : Controlled p V) (w : Vec 32) (y : Vec n) :
    (h.walls w).valid y ↔ UnitBox (V.solve y w) := by
  constructor
  · intro hv i
    have h₁ := hv (Fin.castAdd n i)
    have h₂ := hv (Fin.natAdd n i)
    simp only [walls,Fin.append_left,Fin.append_right,upper_wall,sub_nonneg] at h₁ h₂
    exact ⟨h₁,h₂⟩
  · intro hu j
    change Fin (n+n) at j
    cases j using Fin.addCases with
    | left j => simpa only [walls,Fin.append_left,solve] using (hu j).1
    | right j => simpa only [walls,Fin.append_right,upper_wall,sub_nonneg,solve] using (hu j).2

end Plane
end DS
end FourTerm
