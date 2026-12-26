module

public import FourTermBound.DVDALatticeLift
public import FourTermBound.DVDALatticeFree

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DA.Lattice
open DD.Binary
variable {d k m n q : ℕ} {u v : Pt k} {p p' : Pt (d+1)}
  {Y : Fin k → Pt n} {ω : Fin k → ℝ} {F : Pt n → ℝ → Prop}
  {w r s : ℝ} {θ : Fin d → ℝ}

lemma weighted {x : Fin k → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hv : ∑ i, |(v i:ℝ)| * ω i ≤ r) (hx : ∀ i, |x i| ≤ ω i*t) :
    |∑ i, (v i:ℝ)*x i| ≤ r*t := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hv ht)
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  rw [abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hx i) (abs_nonneg _)

lemma combo (Y : Fin k → Pt n) (v : Pt k) (i : Fin n) :
    (blend Y v i:ℝ) = ∑ j, (v j:ℝ)*(Y j i:ℝ) := by
  simp only [blend,Int.cast_sum,Int.cast_mul]

lemma blend_fits {Y : Fin k → Pt (d+1)}
    (h : Free (Fits q θ w) Y ω) (hw : 0 ≤ w)
    (hv : ∑ i, |(v i:ℝ)| * ω i ≤ r) : Fits q θ w (blend Y v) r := by
  constructor
  · rw [combo]
    exact weighted (Nat.cast_nonneg _) hv (fun i => (h.small i).1)
  intro i
  rw [defect,combo,combo,sum_mul,← sum_sub_distrib]
  simp only [mul_assoc,← mul_sub]
  exact weighted (x:=fun j => defect θ (Y j) i) hw hv (fun j => (h.small j).2 i)

end DA.Lattice
end FourTerm
