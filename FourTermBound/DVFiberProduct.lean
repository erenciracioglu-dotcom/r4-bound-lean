module

public import FourTermBound.DVFiberScale

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace FiberSum
open Matrix
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β]
  {A : Matrix α α ℤ} {B : Matrix α β ℤ} {z : α → ℤ} {x : β → ℤ}

variable {E : α → ℝ} {D : β → ℝ} {Y a δ : ℝ} {w : α → ℤ}
  {f : α → ℝ → ℝ} {g : β → ℝ → ℝ}

structure Shape (g : β → ℝ → ℝ) (a : ℝ) : Prop where
  nonneg : ∀ i x, 0 ≤ g i x
  cap : ∀ i x, |g i x| ≤ exp a
  lip : ∀ i x y, |g i x-g i y| ≤ exp a * |x-y|
  vanish : ∀ i x, 3 < |x| → g i x=0

structure Nodes (g : β → ℝ → ℝ) (D : β → ℝ) (a : ℝ) : Prop extends Shape g a where
  pos : ∀ i, 0 < D i
  mass : ∀ i, ∑ n ∈ interval (3*D i), g i ((n:ℝ)/D i) = D i

def density (g : β → ℝ → ℝ) (t : β → ℝ) := ∏ i, g i (t i)

def prob (g : β → ℝ → ℝ) (D : β → ℝ) (x : β → ℤ) :=
  density g (scaled D x) / (∏ i, D i)

lemma Nodes.nonneg_at (h : Nodes g D a) (x : β → ℤ) : 0 ≤ prob g D x :=
  div_nonneg (prod_nonneg fun _ _ => h.nonneg _ _) (prod_pos fun i _ => h.pos i).le

lemma Nodes.total (h : Nodes g D a) : ∑ x ∈ box D 3, prob g D x = 1 := by
  have hh := prod_univ_sum (fun i => interval (3*D i)) (fun i n => g i ((n:ℝ)/D i))
  simp_rw [h.mass] at hh
  simp only [prob,density,scaled,box,div_eq_mul_inv,← Finset.sum_mul]
  simp only [div_eq_mul_inv] at hh
  rw [← hh,mul_inv_cancel₀ (prod_pos fun i _ => h.pos i).ne']

lemma Nodes.out (h : Nodes g D a) (hx : x ∉ box D 3) :
    density g (scaled D x) = 0 := by
  rw [box_mem,not_forall] at hx
  obtain ⟨i,hi⟩ := hx
  apply prod_eq_zero (mem_univ i)
  apply h.vanish
  rwa [scaled,abs_div,abs_of_pos (h.pos i),lt_div_iff₀ (h.pos i),← not_le]

lemma Nodes.on_support (h : Nodes g D a) (hx : x ∈ box D 3) (i : β) :
    |scaled D x i| ≤ 3 := by
  rw [scaled,abs_div,abs_of_pos (h.pos i),div_le_iff₀ (h.pos i)]
  exact box_mem.mp hx i

def kernel (M : Matrix α α ℝ) (N : Matrix α β ℝ)
    (f : α → ℝ → ℝ) (y : α → ℝ) (t : β → ℝ) :=
  density f (solve M N y t) / |M.det|

def mixed (M : Matrix α α ℝ) (N : Matrix α β ℝ) (D : β → ℝ)
    (f : α → ℝ → ℝ) (g : β → ℝ → ℝ) (y : α → ℝ) :=
  ∑ x ∈ box D 3, prob g D x * kernel M N f y (scaled D x)

def raw (A : Matrix α α ℤ) (B : Matrix α β ℤ) (E : α → ℝ) (D : β → ℝ)
    (f : α → ℝ → ℝ) (g : β → ℝ → ℝ) (z : α → ℤ) :=
  ∑ x ∈ box D 3, prob g D x *
    ∑ v ∈ box E 3, if A.mulVec v+B.mulVec x=z then prob f E v else 0

theorem outside (hz : z ∉ lattice A B) : raw A B E D f g z = 0 := by
  apply sum_eq_zero
  intro x _
  have hh (v) : A.mulVec v+B.mulVec x ≠ z := fun h => hz (mem_lattice.mpr ⟨x,v,h⟩)
  simp [hh]

end FiberSum
end FourTerm
