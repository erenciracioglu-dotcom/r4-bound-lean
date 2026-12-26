module

public import FourTermBound.DVCubeIndex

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

lemma Covers.units [DecidableEq α] {H : AddSubgroup (α → ℤ)}
    (h : ∀ i, q • unitAt i ∈ H) : Covers H q := by
  intro x
  have eq : x = ∑ t, x t • unitAt t := by
    funext t
    simp [zsmul_eq_mul,unitAt,mul_ite]
  rw [eq,smul_sum]
  apply H.sum_mem
  intro i _
  rw [smul_comm]
  exact H.zsmul_mem (h i) _

omit [Fintype α] in
lemma Covers.mult {H : AddSubgroup (α → ℤ)} (h : Covers H q) (r : ℕ) :
    Covers H (q*r) := by
  intro x
  rw [mul_smul]
  exact h _

abbrev Var (j : ℕ) := Option (Fin j)
abbrev Tensor (j : ℕ) := Var j × Var j

def linear (X : Data n j) : (Var n → ℤ) →+ (Var j → ℤ) where
  toFun f i := coord (hom X i) f
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

def pull (X : Data n j) : (Tensor n → ℤ) →+ (Tensor j → ℤ) where
  toFun f a := ∑ s, ∑ t, f (s,t) * hom X a.1 s * hom X a.2 t
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [add_mul,sum_add_distrib]

def tensor (a c : Var n → ℤ) (p : Tensor n) := a p.1 * c p.2

lemma pull_tensor (X : Data n j) (a c : Var n → ℤ) :
    pull X (tensor a c) = tensor (linear X a) (linear X c) := by
  funext p
  change ∑ s, ∑ t, a s*c t * hom X p.1 s * hom X p.2 t =
    dotInt a (hom X p.1) * dotInt c (hom X p.2)
  simp only [dotInt,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma linear_cover (h : Duals X q) : Covers (linear X).range q := by
  obtain ⟨η,hη⟩ := h
  apply Covers.units
  intro i
  apply AddMonoidHom.mem_range.mpr
  refine ⟨η i,?_⟩
  funext t
  change coord (hom X t) (η i) = _
  rw [hη.dual]
  simp [unitAt,eq_comm (a:=i)]

lemma pull_cover (h : Duals X q) : Covers (pull X).range (q^2) := by
  have hl := linear_cover h
  apply Covers.units
  rintro ⟨i,l⟩
  obtain ⟨a,ha⟩ := AddMonoidHom.mem_range.mp (hl (unitAt i))
  obtain ⟨c,hc⟩ := AddMonoidHom.mem_range.mp (hl (unitAt l))
  apply AddMonoidHom.mem_range.mpr
  refine ⟨tensor a c,?_⟩
  rw [pull_tensor,ha,hc]
  funext p
  rcases p with ⟨s,t⟩
  by_cases hi : s=i <;> by_cases hl : t=l <;>
    simp [tensor,unitAt,hi,hl,sq]

end Cubes
end FourTerm
