module

public import FourTermBound.DVCZPeeling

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

variable {ρ κ σ θ : ℝ}

def test (f : G → ℝ) (β : ℝ) (z x : G) := f (z+x) - β

def Child (V : Finset G) (f : G → ℝ) (β E : ℝ) :=
  ∀ A ⊆ V, ∀ C ⊆ V, ∀ z,
    node A C (size V) (test f β z) ≤ E * weight A C (size V)

omit [Fintype G] in
lemma test_move (f : G → ℝ) (β : ℝ) (z x : G) :
    moved (test f β z) x = test f β (z+x) := by
  ext r
  simp only [moved,test,add_assoc]

omit [Fintype G] in
lemma test_mono (h : β' ≤ β) (A C : Finset G) (b : ℝ) (f : G → ℝ) (z : G) :
    node A C b (test f β z) ≤ node A C b (test f β' z) :=
  div_le_div_of_nonneg_right
    (sum_le_sum fun _ _ => sum_le_sum fun _ _ => sub_le_sub_left h _) (sq_nonneg _)

omit [Fintype G] in
lemma Child.mono (h : Child V f β E) (hβ : β ≤ β') (he : E ≤ D) : Child V f β' D :=
  fun A ha C hc z => (test_mono hβ _ _ _ _ _).trans
    ((h A ha C hc z).trans (mul_le_mul_of_nonneg_right he (weight_nn _ _ _)))

omit [Fintype G] in
lemma Child.pieces (h : Child V f β E) (A C : Finset G) (z s x y : G) :
    node (piece V A x) (piece V C y) (size V) (moved (test f β z) s) ≤
      E * weight (piece V A x) (piece V C y) (size V) := by
  rw [test_move]
  exact h _ (piece_sub _ _ _) _ (piece_sub _ _ _) _

lemma Child.returned (hs : Child V f β' E) (he : 0 ≤ E)
    (ha : Covers P A V) (hp : P.Nonempty) (hv : V.Nonempty)
    (h : Stable μ V q) (hq : 0 ≤ q)
    (hβ : 0 ≤ β') (hβ' : q^2 * β' ≤ β) (hf : ∀ x, 0 ≤ f x)
    (hb : 0 < b) (hc : ReturnedCost P V A C b w) (z : G) :
    joint μ A C b (test f β z) ≤ q*(size P/b) * (E * (w * weight A C b)) := by
  apply (return_bound ha hp hv h hq hβ hβ' (f:=fun x => f (z+x)) (fun x => hf _) hb C).trans
  exact mul_le_mul_of_nonneg_left (returned_pot hc μ he (F:=test f β' z)
    (fun x s => hs.pieces A C z s x (s-x))) (mul_nonneg hq (div_nonneg (size_nonneg _) hb.le))

omit [Fintype G] [AddCommGroup G] in
lemma avg_quart {X : G → ℝ} (hp : P.Nonempty) (hx : ∀ i ∈ P, 0 ≤ X i)
    (hb : 0 < b) (hm : av P X ≤ b) : av P (fun y => quart (X y)) ≤ quart b := by
  have h := avg_mono (s:=P) (fun i hi => quart_tangent (div_nonneg (hx i hi) hb.le))
  rw [mul_avg,avg_add,avg_const hp] at h
  have hg : av P (fun i => quart (X i/b)) ≤ 1 := by
    linarith only [h,avg_norm_le hb hm]
  rw [avg_congr (s:=P) (fun i hi => quart_div (hx i hi) b),avg_norm,div_le_one (quart_pos hb)] at hg
  exact hg

end CZ
end FourTerm
