module

public import FourTermBound.DVCZReturnedPot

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

open ShiftRoth.Pair ShiftRoth.Pair.Optimize
local notation "av" => ShiftRoth.avg
variable {h d M : ℝ}

def rest (V A : Finset G) (x : G) := A.filter fun z => z-x ∉ V

omit [Fintype G] in
lemma rest_sub (V A : Finset G) (x : G) : rest V A x ⊆ A := filter_subset _ _

omit [Fintype G] in
lemma peel_sum (V A : Finset G) (x : G) (F : G → ℝ) :
    (∑ z ∈ rest V A x, F z) + (∑ u ∈ piece V A x, F (x+u)) = ∑ z ∈ A, F z := by
  have he : ∑ u ∈ piece V A x, F (x+u) = ∑ z ∈ A.filter (fun z => z-x ∈ V), F z := by
    apply sum_bij (fun u _ => x+u)
    · intro u hu
      exact mem_filter.mpr ⟨(mem_filter.mp hu).2,by simpa using (mem_filter.mp hu).1⟩
    · exact fun _ _ _ _ h => add_left_cancel h
    · intro z hz
      refine ⟨z-x,mem_filter.mpr ⟨(mem_filter.mp hz).2,?_⟩,add_sub_cancel x z⟩
      simpa using (mem_filter.mp hz).1
    exact fun _ _ => rfl
  rw [he,add_comm]
  exact sum_filter_add_sum_filter_not A (fun z => z-x ∈ V) F

omit [Fintype G] in
lemma peel_size (V A : Finset G) (x : G) :
    size (rest V A x) + size (piece V A x) = size A := by
  simpa only [sum_size_mul,mul_one] using peel_sum V A x (fun _ => 1)

omit [Fintype G] in
lemma rest_lt (h : 0 < localD V A x) : (rest V A x).card < A.card := by
  have hs : 0 < size (piece V A x) := lt_of_not_ge (fun hn =>
    (not_le.mpr h) (div_nonpos_of_nonpos_of_nonneg hn (size_nonneg _)))
  have he : size (rest V A x) < size A := by linarith only [peel_size V A x,hs]
  unfold size at he
  exact_mod_cast he

omit [Fintype G] in
lemma peel_count (hc : Covers P C V) (A : Finset G) (x : G) (F : G → ℝ) :
    ∑ y ∈ P, total (piece V A x) (piece V C y) (moved F (x+y)) =
    size V * (total A C F - total (rest V A x) C F) := by
  unfold total
  rw [sum_comm,← peel_sum V A x (fun z => ∑ y ∈ C, F (z+y)),add_sub_cancel_left,mul_sum]
  apply sum_congr rfl
  intro u _
  rw [← sum_size_mul,← piece_sum hc (fun z _ => F (x+u+z))]
  exact sum_congr rfl fun y _ => sum_congr rfl fun v _ => by
    unfold moved; rw [show x+y+(u+v) = x+u+(y+v) by abel]

omit [Fintype G] in
lemma peel (hc : Covers P C V) (hv : V.Nonempty) (hp : P.Nonempty)
    (A : Finset G) (x : G) (F : G → ℝ) (b : ℝ) :
    node A C b F = node (rest V A x) C b F + (size V/b)*(size P/b) *
      av P (fun y => node (piece V A x) (piece V C y) (size V) (moved F (x+y))) := by
  simp only [node,ShiftRoth.avg,← sum_div,peel_count hc A x F]
  have hv' := size_pos.mpr hv
  have hp' := size_pos.mpr hp
  simp only [div_eq_mul_inv]
  field_simp
  ring

end CZ
end FourTerm
