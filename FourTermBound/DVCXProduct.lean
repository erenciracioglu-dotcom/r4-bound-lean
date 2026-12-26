module

public import FourTermBound.DVCXPencil
public import FourTermBound.DVCXDiagonal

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
variable {m a b k : ℕ} {r C : ℝ} {H : Pencil a b m} {A : Hess m}

variable {P : Fin a → Form m} {Q : Fin b → Form m} {l : ℕ} {κ : ℝ}

theorem Blocks.base (D : Blocks P l κ) (hκ : 0 < κ) (hk : k < l)
    (Q : Fin b → Form m) : BaseBound (pencil P Q) k (l/κ) := by
  intro x r hr h j
  obtain ⟨i,hi⟩ := h.diagonal hk (D.row j) (D.col j) (fun i i' he => by
    rw [pencil_eq]
    exact sum_eq_zero fun v _ => by rw [D.off j i i' he v,mul_zero])
  rw [pencil_eq,sum_eq_single_of_mem j (mem_univ _)
    (fun v _ hv => by rw [D.free j i v hv,mul_zero]),abs_mul] at hi
  rw [div_mul_eq_mul_div,le_div_iff₀ hκ]
  exact (mul_le_mul_of_nonneg_left (D.diag j i) (abs_nonneg _)).trans hi

lemma dim_count (n : ℕ) (hn : 0 < n) : (n+1)*(n-1)+1 = n^2 := by
  rw [Nat.mul_sub,Nat.mul_one]
  have h : n+1 ≤ (n+1)*n := Nat.le_mul_of_pos_right _ hn
  have e : (n+1)*n=n^2+n := by ring
  omega

theorem Blocks.adjust (D : Blocks P l κ) (hκ : 0 < κ) (hl : 0 < l)
    (ha : 0 < a) (hd : (a+b)^2 ≤ l) (Q : Fin b → Form m) :
    ∃ A, Adjusts (pencil P Q) A (a+b-1) (l/κ) := by
  have hk : (a+b+1)*(a+b-1) < l := by
    rw [← dim_count (a+b) (by omega)] at hd
    exact hd
  exact (D.base hκ hk Q).adjust (by positivity)

end CX
end FourTerm
