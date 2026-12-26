module

public import FourTermBound.DVGridProduct
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Data.Fintype.Sigma

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace CX
open scoped Pointwise
abbrev Coefs (a b : ℕ) := Vec a × Vec b
abbrev Hess (m : ℕ) := Fin m → Vec m
abbrev Pencil (a b m : ℕ) := Coefs a b →ₗ[ℝ] Hess m
variable {m a b k : ℕ} {r C : ℝ} {H : Pencil a b m} {A : Hess m}

/-- Entrywise error at most r from a sum of at most k outer products. -/
def Low (A : Hess m) (k : ℕ) (r : ℝ) :=
  ∃ (ι : Type) (_ : Fintype ι) (L R : ι → Vec m), Fintype.card ι ≤ k ∧
    ∀ i j, |A i j - ∑ z, L z i * R z j| ≤ r

namespace Low

lemma small (h : ∀ i j, |A i j| ≤ r) : Low A k r :=
  ⟨Empty,inferInstance,0,0,by simp,by simpa using h⟩

lemma weaken (h : Low A k r) {k' : ℕ} {r' : ℝ} (hk : k ≤ k') (hr : r ≤ r') : Low A k' r' := by
  obtain ⟨ι,i,L,R,hi,h⟩ := h
  exact ⟨ι,i,L,R,hi.trans hk,fun x y => (h x y).trans hr⟩

lemma scale (h : Low A k r) (t : ℝ) : Low (t • A) k (|t| * r) := by
  obtain ⟨ι,i,L,R,hi,h⟩ := h
  refine ⟨ι,i,t • L,R,hi,fun x y => ?_⟩
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sum,← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (h x y) (abs_nonneg _)

lemma average {α : Type} [Fintype α] (F : α → Hess m) (w : α → ℝ)
    (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1) (h : ∀ i, Low (F i) k 1) :
    Low (∑ i, w i • F i) (Fintype.card α * k) 1 := by
  choose ι hι L R hcard hL using h
  let _ : ∀ i, Fintype (ι i) := hι
  refine ⟨Σ i, ι i,inferInstance,(fun t x => w t.1*L t.1 t.2 x),
    (fun t => R t.1 t.2),?_,fun x y => ?_⟩
  · rw [Fintype.card_sigma]
    apply (sum_le_sum fun i _ => hcard i).trans
    simp only [sum_const,card_univ,smul_eq_mul,le_refl]
  rw [Fintype.sum_sigma]
  unfold Hess Vec at F
  simp only [Hess,Vec,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sum,← sum_sub_distrib,← mul_sub]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ hs.le
  apply sum_le_sum
  intro i _
  rw [abs_mul,abs_of_pos (hw i)]
  exact mul_le_of_le_one_right (hw i).le (hL i x y)

end Low
end CX
end FourTerm
