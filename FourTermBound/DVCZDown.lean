module

public import FourTermBound.DVCZAxes
public import FourTermBound.DVCZRoot

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace CZ
open ShiftRoth ShiftRoth.Pair ShiftRoth.Pair.Optimize ShiftRoth.Pair.Optimize.Levels
set_option exponentiation.threshold 4096
variable {G : Type} [Fintype G] [AddCommGroup G]
variable {Γ Λ : Finset (CharG G)} {a L b r u : ℝ}
variable {A C U P : Finset G}

variable {n m : ℕ} {δ : ℝ}

variable {x y : Fin m → G}

variable {Ξ : Finset (CharG (Fin m → G))} {K : ℝ}

lemma axes_ball (x : Fin m → G) (hx : x ∈ copies (ball (parts Ξ) r) m) :
    x ∈ ball Ξ (m*r) := by
  have hs (i : Fin m) : atAxis i (x i) ∈ ball Ξ r := by
    refine mem_ball.mpr fun χ hχ => ?_
    exact mem_ball.mp (copies_mem.mp hx i) (χ.compAddMonoidHom (atAxis i))
      (mem_image.mpr ⟨(i,χ),mem_product.mpr ⟨mem_univ _,hχ⟩,rfl⟩)
  have ht (s : Finset (Fin m)) : ∑ i ∈ s, atAxis i (x i) ∈ ball Ξ (s.card*r) := by
    induction s using Finset.induction_on with
    | empty => simp only [sum_empty,card_empty,Nat.cast_zero,zero_mul]; exact ball_zero _ le_rfl
    | @insert i s hi ih =>
      rw [sum_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
      exact ball_add (hs i) ih (by linarith only)
  simpa only [along,card_univ,Fintype.card_fin] using ht univ

lemma descend (hv : u ≤ r) (hm : m*u ≤ r)
    (hs : C ⊆ ball (Γ ∪ parts Ξ) u) :
    copies C m ⊆ ball (together Γ m ∪ Ξ) r := by
  intro x hx
  have hu := ball_reduce (show Γ ⊆ Γ ∪ parts Ξ from subset_union_left) hv
  have ht : x ∈ ball (together Γ m) r := by
    rw [together_ball]
    exact copies_mem.mpr fun i => hu (hs (copies_mem.mp hx i))
  have hw : x ∈ copies (ball (parts Ξ) u) m :=
    copies_mem.mpr fun i => ball_reduce subset_union_right le_rfl (hs (copies_mem.mp hx i))
  apply mem_ball.mpr
  intro χ hχ
  rcases mem_union.mp hχ with hχ|hχ
  · exact mem_ball.mp ht χ hχ
  exact mem_ball.mp (ball_mono _ hm (axes_ball x hw)) χ hχ

def Gain (A : Finset G) (b L : ℝ) (m : ℕ) (Γ : Finset (CharG G)) (r τ : ℝ) :=
  ∃ s, 1 ≤ s ∧ s ≤ 3*L ∧ ∃ Λ : Finset (CharG G), ∃ v, 0 < v ∧
    size Λ ≤ m*(increment L*s) ∧ Paid r v τ ∧
    ∀ V ⊆ ball (Γ ∪ Λ) v, V.Nonempty → Lifted A V b s m

lemma Improvement.down (h : Improvement (copies A m) (b^m) L (together Γ m) r a)
    (hb : 0 < b) (hm : 0 < m) : Gain A b L m Γ r (a+log m) := by
  obtain ⟨s,h₁,h₂,Ξ,v,hv,hΞ,hr,hb'⟩ := h
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  have ho : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  refine ⟨s,h₁,h₂,parts Ξ,v/m,div_pos hv.pos hp,(parts_card Ξ).trans
    (mul_le_mul_of_nonneg_left hΞ hp.le),hr.trans ?_,fun V hV hn => ?_⟩
  · rw [Paid,exp_log hp,mul_div_cancel₀ _ hp.ne']
  exact (hb' _ (descend (div_le_self hv.pos.le ho) (mul_div_cancel₀ _ hp.ne').le hV)
    (copies_ne hn m)).lift_down hb hm

end CZ
end FourTerm
