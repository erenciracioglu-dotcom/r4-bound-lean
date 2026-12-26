module

public import FourTermBound.DVCZCells
public import FourTermBound.DVCZPieces

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace CZ
open ShiftRoth
set_option exponentiation.threshold 4096
variable {G : Type} [Fintype G] [AddCommGroup G]
variable {Γ Λ : Finset (CharG G)} {a L b r u w K p : ℝ}
variable {A C U P : Finset G} {m n : ℕ}

variable {x y : G}

variable {η R η' : ℝ} {f : G → ℝ}

variable {μ : Law G} {t c τ : ℝ}

variable {β D E : ℝ}

variable {F : G → ℝ} {V W B : Finset G}

variable {z s : G}

def moved (F : G → ℝ) (z : G) (x : G) := F (z+x)

omit [Fintype G] in
lemma double_sum (ha : Covers P A V) (hc : Covers P C V) (F T : G → ℝ) :
    ∑ x ∈ P, ∑ y ∈ P, total (piece V A x) (piece V C y)
      (fun u => T u * moved F (x+y) u) = total V V T * total A C F := by
  have e (x : G) :
      ∑ y ∈ P, total (piece V A x) (piece V C y) (fun s => T s * moved F (x+y) s) =
      ∑ u ∈ piece V A x, ∑ v ∈ V, T (u+v) * ∑ z ∈ C, F ((x+u)+z) := by
    unfold total
    rw [sum_comm]
    apply sum_congr rfl
    intro u _
    simp only [mul_sum]
    rw [← piece_sum hc (fun z v => T (u+v) * F ((x+u)+z))]
    exact sum_congr rfl fun y _ => sum_congr rfl fun v _ => by
      unfold moved; rw [show x+y+(u+v)=x+u+(y+v) by abel]
  simp only [e,← sum_mul]
  rw [piece_sum ha (fun w u => (∑ v ∈ V, T (u+v)) * ∑ z ∈ C, F (w+z))]
  simp only [← mul_sum,← sum_mul,total]

def overlap (μ : Law G) (V : Finset G) :=
  joint μ V V (size V) (fun _ => 1)

lemma match_sum (ha : Covers P A V) (hc : Covers P C V) (F : G → ℝ) (μ : Law G) :
    ∑ x ∈ P, ∑ y ∈ P, joint μ (piece V A x) (piece V C y) (size V) (moved F (x+y)) =
      overlap μ V * total A C F := by
  simp only [joint_eq,overlap,mul_one,← sum_div]
  rw [double_sum ha hc F μ.prob,div_mul_eq_mul_div]

lemma matching (ha : Covers P A V) (hc : Covers P C V) (F : G → ℝ)
    (μ : Law G) (hp : P.Nonempty) (b : ℝ) :
    overlap μ V * node A C b F =
    (size P / b)^2 * ShiftRoth.avg P (fun x => ShiftRoth.avg P fun y =>
      joint μ (piece V A x) (piece V C y) (size V) (moved F (x+y))) := by
  simp only [ShiftRoth.avg,← sum_div,match_sum ha hc,node]
  have hp' := size_pos.mpr hp
  rw [div_pow]
  simp only [div_eq_mul_inv]
  field_simp

lemma overlap_min (μ : Law G) (hw : W ⊆ V)
    (hg : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ W, x-y-z ∈ V)
    (ht : μ.mean (missed U) ≤ τ) :
    density W (size V) * (1-τ) ≤ overlap μ V := by
  have hh := density_nn W (size_nonneg V)
  apply le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left ht 1) hh)
  rw [← μ.const 1,← Law.sub,← Law.left]
  apply Law.mono
  intro s
  by_cases h : ∃ x ∈ U, ∃ y ∈ U, x-y=s
  · obtain ⟨x,hx,y,hy,rfl⟩ := h
    rw [missed,flag_zero (not_not.mpr ⟨x,hx,y,hy,rfl⟩),sub_zero,mul_one,mul_one]
    unfold density hits
    apply div_le_div_of_nonneg_right _ (size_nonneg V)
    have he : ∑ z ∈ W, flag (x-y-z ∈ V) = size W := by
      rw [sum_flag,filter_true_of_mem (hg x hx y hy)]
    exact he.ge.trans (sum_le_sum_of_subset_of_nonneg hw (fun _ _ _ => flag_nn _))
  rw [missed,flag_one h,sub_self,mul_zero,mul_one]
  exact div_nonneg (sum_nonneg fun _ _ => flag_nn _) (size_nonneg _)

end CZ
end FourTerm
