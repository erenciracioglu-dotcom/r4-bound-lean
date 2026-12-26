module

public import FourTermBound.DVDNMesh

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DN
variable {n : ℕ} {τ : ℝ} {δ : Fin n → ℝ}

attribute [local irreducible] K E B P T
variable {p : ℕ} {I : Box}

variable {A : RealSquare n} {X Y : Draw n}

/-- Replace τ/(4n) on the diagonal by τ/4. All interval lengths,
other centers and allowed step sizes are unchanged. Include endpoints. -/
def Admissible (τ : ℝ) (δ : Fin n → ℝ) (X Y : Draw n) : Prop :=
  ∀ i j, |δ i * (X i j:ℝ) - (if i = j then τ/4 else 0)| ≤ jitter τ n ∧
    |δ i * (Y i j:ℝ)| ≤ jitter τ n

def noise (τ : ℝ) (A : RealSquare n) (i j : Fin n) :=
  A i j - (if i = j then τ/4 else 0)

def Narrow (τ : ℝ) (A : RealSquare n) :=
  ∀ i j, |noise τ A i j| ≤ 2*jitter τ n

lemma Admissible.narrow (h : Admissible τ δ X Y) : Narrow τ (spatial δ X Y) := by
  intro i j
  rw [noise,spatial,Matrix.of_apply,Int.cast_add,mul_add,add_sub_right_comm,two_mul]
  exact (abs_add_le _ _).trans (add_le_add (h i j).1 (h i j).2)

lemma jitter_total (τ : ℝ) (n : ℕ) :
    (n+32:ℝ)*(2*jitter τ n) = τ/500 := by
  rw [jitter]
  field_simp
  ring

lemma Narrow.sum (h : Narrow τ A) (ht : 0 < τ) (i : Fin n) :
    ∑ j, |noise τ A i j| ≤ τ/500 := by
  apply (sum_le_sum (s:=univ) (fun j _ => h i j)).trans
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← jitter_total τ n]
  exact mul_le_mul_of_nonneg_right (by linarith only) (by have := jitter_pos (n:=n) ht;positivity)

lemma Narrow.row (h : Narrow τ A) (ht : 0 < τ) (i : Fin n) :
    ∑ j, |A i j| ≤ τ/4+τ/500 := by
  have he (j : Fin n) :
      |A i j| ≤ (if i = j then τ/4 else 0) + |noise τ A i j| := by
    rw [noise]
    have h₀ : 0 ≤ (if i = j then τ/4 else 0) := by split <;> positivity
    have hh := abs_add_le (if i = j then τ/4 else 0) (A i j - (if i = j then τ/4 else 0))
    rwa [add_sub_cancel,abs_of_nonneg h₀] at hh
  apply (sum_le_sum (s:=univ) fun j _ => he j).trans
  rw [sum_add_distrib,sum_ite_eq,ite_eq_left (mem_univ i)]
  exact add_le_add le_rfl (h.sum ht i)

end DN
end FourTerm
