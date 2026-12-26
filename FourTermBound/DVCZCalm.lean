module

public import FourTermBound.DVCZChoiceCell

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

omit [Fintype G] in
lemma node_cap (h : ∀ x, F x ≤ E) (A C : Finset G) (b : ℝ) :
    node A C b F ≤ E * (density A b*density C b) := by
  have ht : total A C F ≤ size A * (size C * E) :=
    sum_bound fun _ _ => sum_bound fun _ _ => h _
  exact (div_le_div_of_nonneg_right ht (sq_nonneg b)).trans_eq (by unfold density; ring)

lemma small_quart {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (he : x*y ≤ 1)
    (hh : 0 ≤ w) (hs : x*y ≤ w^2) : x*y ≤ w * pot x y := by
  have hq := quart_low he
  have hw : quart (x*y)^2 ≤ w := by
    rw [quart_sq]
    exact (sqrt_le_iff.mpr ⟨hh,hs⟩)
  have h₁ := mul_le_mul_of_nonneg_left hq (quart_nn (x*y))
  rw [pot,← quart_mul hx]
  exact (quart_pow (mul_nonneg hx hy)).symm.le.trans
    ((show quart (x*y)^4 = quart (x*y)^2 * (quart (x*y)*quart (x*y)) by ring).le.trans
      (mul_le_mul hw (by simpa only [mul_one] using h₁) (by have := quart_nn (x*y); positivity) hh))

omit [Fintype G] [AddCommGroup G] in
lemma density_one (ha : A ⊆ B) (hb : B.Nonempty) : density A (size B) ≤ 1 :=
  (div_le_one (size_pos.mpr hb)).mpr (size_mono ha)

omit [Fintype G] in
lemma node_small (ha : A ⊆ B) (hc : C ⊆ B) (hb : B.Nonempty)
    (hf : ∀ x, F x ≤ E) (he : 0 ≤ E)
    (hw : 0 ≤ w) (hs : density A (size B) ≤ w^2) :
    node A C (size B) F ≤ E*w*weight A C (size B) := by
  have hh := mul_le_of_le_one_right (density_nn A (size_nonneg B)) (density_one hc hb)
  rw [mul_assoc]
  exact (node_cap hf _ _ _).trans (mul_le_mul_of_nonneg_left
    (small_quart (density_nn A (size_nonneg B)) (density_nn C (size_nonneg B))
      (hh.trans (density_one ha hb)) hw (hh.trans hs)) he)

namespace Step
variable {J : Step G}

omit [Fintype G] in
lemma inherit_calm (J : Step G)
    (solve : ∀ A ⊆ J.parent, ∀ C ⊆ J.parent, A.Nonempty → C.Nonempty →
      J.Calm A → J.Calm C → J.Goal A C) : Child J.parent J.f J.old J.target := by
  intro A ha C hc
  change J.Goal A C
  generalize he : A.card+C.card = n
  induction n using Nat.strong_induction_on generalizing A C with
  | ind n ih =>
    rcases A.eq_empty_or_nonempty with hA|hA
    · subst A; exact J.goal_empty C
    rcases C.eq_empty_or_nonempty with hC|hC
    · subst C; exact goal_swap (J.goal_empty A)
    by_cases h₁ : J.Calm A
    · by_cases h₂ : J.Calm C
      · exact solve A ha C hc hA hC h₁ h₂
      apply goal_swap
      exact reduce h₂ hC ha hA (fun C' hs ht =>
        ih (C'.card+A.card) (by omega) C' (hs.trans hc) A ha rfl)
    exact reduce h₁ hA hc hC (fun A' hs ht =>
      ih (A'.card+C.card) (by omega) A' (hs.trans ha) C hc rfl)

omit [Fintype G] in
lemma stop (J : Step G) (hf : ∀ x, J.f x ≤ exp u) (ht : exp (-9*u) ≤ J.target)
    (ha : A ⊆ J.parent) (hc : C ⊆ J.parent)
    (hs : J.ratio A ≤ exp (-20*u)) : J.Goal A C := by
  intro z
  have hw : J.ratio A ≤ exp (-10*u)^2 := by
    rw [← exp_nat_mul]
    exact hs.trans_eq (by push_cast; ring_nf)
  have hh (x) : test J.f J.old z x ≤ exp u :=
    (sub_le_self _ (J.positive.trans J.drop)).trans (hf _)
  apply (node_small ha hc J.present hh (exp_pos _).le (exp_pos _).le hw).trans
  apply mul_le_mul_of_nonneg_right _ (weight_nn _ _ _)
  rw [← exp_add,show u+-10*u = -9*u by ring]
  exact ht
end Step

end CZ
end FourTerm
