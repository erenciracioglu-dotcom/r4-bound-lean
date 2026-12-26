module

public import FourTermBound.DVSeriesSpectrum

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Cubes
namespace Series
open DM Cubes.Count
variable {j n l m q L : ℕ} {a b h t N S R : ℝ}
variable {ν : Pos j → ℝ} {s t' : Finset (Col j)} {f g : Col j → ℂ}
variable {A D : ℝ} {M : ℕ}

variable {B : Block j l} {r : Test j l} {x : Pos j → ℤ}

lemma pool_bound {u : Col j} (h : u ∈ pool j L) (i : Var j) :
    |(u i:ℝ)| ≤ L := by
  have ht := abs_le.mpr (mem_Icc.mp (Fintype.mem_piFinset.mp h i))
  exact_mod_cast ht

lemma product_bound {u v : Col j} (hu : u ∈ pool j L) (hv : v ∈ pool j L)
    (i : Pos j) : |(productCol u v i:ℝ)| ≤ 3*(L:ℝ)^2 := by
  have he (i k) : |(u i:ℝ)*v k| ≤ (L:ℝ)^2 := by
    rw [abs_mul,sq]
    exact mul_le_mul (pool_bound hu i) (pool_bound hv k) (abs_nonneg _) (Nat.cast_nonneg _)
  change |(gather (tensor u v) i:ℝ)| ≤ _
  rcases i with (_|i)|p <;> simp only [gather,tensor,Int.cast_mul,Int.cast_add]
  · exact (he _ _).trans (by nlinarith only [sq_nonneg (L:ℝ)])
  · exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (he _ _) (he _ _))) (he _ _))).trans (by linarith)
  exact ((abs_add_le _ _).trans (add_le_add (he _ _) (he _ _))).trans
    (by nlinarith only [sq_nonneg (L:ℝ)])

lemma Valid.output (p : Valid B L S a) (u : Batch j l) (hu : u ∈ B.all) (k : Pos j) :
    |(poly u k:ℝ)| ≤ 8*S := by
  obtain ⟨hb,ht⟩ := mem_product.mp hu
  have he (i : Fin l) : |(productCol (u.2 i).1 (u.2 i).2 k:ℝ)| ≤ 3*(L:ℝ)^2 := by
    obtain ⟨hx,hy⟩ := mem_product.mp (Fintype.mem_piFinset.mp ht i)
    exact product_bound ((p.left i).sub hx) ((p.right i).sub hy) k
  have hl : |(linear u.1 k:ℝ)| ≤ S := by
    cases k with
    | inl i => exact p.head _ hb i
    | inr _ => simpa [linear] using (zero_le_one.trans p.scale)
  simp only [poly,Pi.add_apply,Finset.sum_apply,Int.cast_add,Int.cast_sum]
  apply ((abs_add_le _ _).trans (add_le_add hl ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun i _ => he i)))).trans
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  linarith only [p.total,p.scale]

theorem Valid.estimate (p : Valid B L S a) (r : Test j l) (hr : a^4 ≤ R) :
    Estimate j (period S a) S a R (value S B.all r.weight poly)
      (transform B.all r.weight poly (period S a)) :=
  Series.estimate (p.spectrum r) (safe p.low p.scale) hr p.output

end Series
end Cubes
end FourTerm
