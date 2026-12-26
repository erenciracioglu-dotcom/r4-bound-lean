module

public import FourTermBound.DVInterpolation

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid CX
namespace DN.Stretch
variable {n m : ℕ} {E L : ℝ}


def LineQuad (f : ℝ → ℝ) : Prop := ∃ a b c, ∀ r, f r = a + b*r + c*r^2

variable {f g : ℝ → ℝ}

lemma LineQuad.add (hf : LineQuad f) (hg : LineQuad g) : LineQuad fun r => f r + g r := by
  obtain ⟨a,b,c,h⟩ := hf
  obtain ⟨x,y,z,k⟩ := hg
  exact ⟨a+x,b+y,c+z,fun r => by simp only [h,k];ring⟩

lemma LineQuad.sum (f : Fin n → ℝ → ℝ) (hf : ∀ i, LineQuad (f i)) :
    LineQuad fun r => ∑ i, f i r := by
  unfold LineQuad at hf
  choose a b c h using hf
  refine ⟨∑ i, a i,∑ i, b i,∑ i, c i,?_⟩
  intro r
  simp only [sum_mul,← sum_add_distrib]
  exact sum_congr rfl fun i _ => h i r

lemma line_eval (Q : Form n) (x y : Vec n) : LineQuad (fun r => Q.eval (go x y r)) := by
  apply LineQuad.add (f:=fun _ => Q.c) ⟨Q.c,0,0,fun _ => by ring⟩
  refine LineQuad.sum (fun i r => Q.l i * go x y r i +
    (∑ j, Q.H i j * go x y r j) * go x y r i / 2) ?_
  intro i
  apply LineQuad.add (f:=fun r => Q.l i * go x y r i)
    ⟨Q.l i * x i,Q.l i * (y i-x i),0,fun r => by unfold go;ring⟩
  simp only [div_eq_mul_inv,sum_mul]
  refine LineQuad.sum (fun j r => Q.H i j * go x y r j * go x y r i * 2⁻¹) ?_
  intro j
  exact ⟨Q.H i j*x j*x i/2,Q.H i j*((y j-x j)*x i+x j*(y i-x i))/2,
    Q.H i j*(y j-x j)*(y i-x i)/2,fun r => by unfold go;ring⟩

lemma LineQuad.equal (hf : LineQuad f) {i j : ℝ} (hi : 0 ≤ i) (hij : i < j)
    (h₁ : f i = f j) (h₂ : f (2*i) = f (2*j)) : f 0 = f 1 := by
  obtain ⟨a,b,c,h⟩ := hf
  rw [h,h] at h₁ h₂ ⊢
  have hb : b = 0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hij.ne)
    linarith only [h₁,h₂]
  have hc : c = 0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr (pow_lt_pow_left₀ hij hi (by decide : 2 ≠ 0)).ne)
    linarith only [h₁,h₂]
  simp [hb,hc]

end DN.Stretch
end FourTerm
