module

public import FourTermBound.DVCZMatching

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

variable {β' q : ℝ} {Q : Finset G}

omit [Fintype G] in
lemma shifted_sum (ha : Covers P A V) (hc : Covers Q C V) (T : G → G → ℝ) :
    ∑ x ∈ P, ∑ y ∈ Q, total (piece V A x) (piece V C y)
      (fun u => T (x+y+u) u) =
      ∑ u ∈ V, ∑ v ∈ V, total A C (fun z => T z (u+v)) := by
  have e (x : G) :
      ∑ y ∈ Q, total (piece V A x) (piece V C y) (fun s => T (x+y+s) s) =
      ∑ u ∈ piece V A x, ∑ v ∈ V, ∑ z ∈ C, T ((x+u)+z) (u+v) := by
    unfold total
    rw [sum_comm]
    apply sum_congr rfl
    intro u _
    rw [← piece_sum hc (fun z v => T ((x+u)+z) (u+v))]
    exact sum_congr rfl fun y _ => sum_congr rfl fun v _ => by
      dsimp only
      rw [show x+y+(u+v)=x+u+(y+v) by abel]
  simp only [e]
  rw [piece_sum ha (fun w u => ∑ v ∈ V, ∑ z ∈ C, T (w+z) (u+v))]
  exact sum_congr rfl fun u _ => sum_comm

def returned (μ : Law G) (P V A C : Finset G) (F : G → ℝ) :=
  ShiftRoth.avg P fun r => μ.mean fun s =>
    node (piece V A r) (piece V C (s-r)) (size V) (moved F s)

lemma return_sum (ha : Covers P A V) (C : Finset G) (F : G → ℝ) (μ : Law G) :
    ∑ r ∈ P, μ.mean (fun s =>
      total (piece V A r) (piece V C (s-r)) (moved F s)) =
    ∑ u ∈ V, ∑ v ∈ V, total A C (fun z => μ.prob (z-(u+v)) * F z) := by
  have hc : Covers univ C V := fun _ _ _ _ => mem_univ _
  rw [← shifted_sum ha hc (fun z w => μ.prob (z-w)*F z)]
  apply sum_congr rfl
  intro x _
  rw [Law.mean,← Equiv.sum_comp (Equiv.addLeft x)
    (fun s => μ.prob s * total (piece V A x) (piece V C (s-x)) (moved F s))]
  apply sum_congr rfl
  intro y _
  simp only [Equiv.coe_addLeft,add_sub_cancel_left,add_sub_cancel_right,total,moved,mul_sum]

lemma returned_eq (ha : Covers P A V) (C : Finset G) (F : G → ℝ) (μ : Law G) :
    returned μ P V A C F =
    (∑ u ∈ V, ∑ v ∈ V, total A C (fun z => μ.prob (z-(u+v)) * F z)) / size V^2 / size P := by
  rw [← return_sum ha C F μ]
  simp only [returned,ShiftRoth.avg,node,Law.mean,← mul_div_assoc,← sum_div]

end CZ
end FourTerm
