module

public import FourTermBound.DVCubeSubset

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Cubes
open DM DM.Cube
variable {α κ : Type} [Fintype α] {n j q : ℕ} {X : Data n j}
variable {m : ℕ} {p : Fin m → Fin n}

omit [Fintype α] in
lemma same_image [AddGroup κ] {f g : κ →+ (α → ℤ)} (hf : Covers f.range q) (hg : Covers g.range q)
    (he : ∀ a i, (f a i:ZMod q) = g a i) : f.range = g.range := by
  apply le_antisymm
  · intro x hx
    obtain ⟨a,rfl⟩ := AddMonoidHom.mem_range.mp hx
    exact (hg.modular (he a)).mpr (AddMonoidHom.mem_range.mpr ⟨a,rfl⟩)
  intro x hx
  obtain ⟨a,rfl⟩ := AddMonoidHom.mem_range.mp hx
  exact (hf.modular (he a)).mp (AddMonoidHom.mem_range.mpr ⟨a,rfl⟩)

variable {Y : Data n j}

def Same (X Y : Data n j) (q : ℕ) := ∀ i t, (X i t : ZMod q) = Y i t

lemma Same.homogeneous (h : Same X Y q) (i : Var j) (t : Var n) :
    (hom X i t:ZMod q) = hom Y i t := by
  cases t with
  | none => rfl
  | some t => exact h i t

lemma Same.affine (h : Same X Y q) (a : Var n → ℤ) (i : Var j) :
    (linear X a i:ZMod q) = linear Y a i := by
  change (dotInt a (hom X i):ZMod q) = dotInt a (hom Y i)
  simp only [dotInt,Int.cast_sum,Int.cast_mul,h.homogeneous]

lemma Same.tensor (h : Same X Y q) (a : Tensor n → ℤ) (i : Tensor j) :
    (pull X a i:ZMod q) = pull Y a i := by
  simp only [pull,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Int.cast_sum,Int.cast_mul,h.homogeneous]

lemma Same.quad (h : Same X Y q) (a : Tensor n → ℤ) (i : Pos j) :
    (square X a i:ZMod q) = square Y a i := by
  change (gather (pull X a) i:ZMod q) = gather (pull Y a) i
  rcases i with (_|i)|p <;> simp only [gather,Int.cast_add,h.tensor]

theorem Same.lattices (h : Same X Y (index (select X p)^2)) (hp : select X p = select Y p)
    (hf : Full (select X p)) :
    (linear X).range = (linear Y).range ∧ (square X).range = (square Y).range := by
  obtain ⟨_,_,h₁,h₂⟩ := subset_cover hf
  rw [hp] at hf
  obtain ⟨_,_,h₃,h₄⟩ := subset_cover hf
  rw [← hp] at h₃ h₄
  exact ⟨same_image h₁ h₃ h.affine,same_image h₂ h₄ h.quad⟩

end Cubes
end FourTerm
