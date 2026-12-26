module

public import FourTermBound.DVCZCases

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

lemma pot_small {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 10^5*x ≤ a) (hu : y ≤ 1000*b) :
    pot x y ≤ pot a b / 2 := by
  rw [pot,pot,← quart_mul hx,← quart_mul ha]
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0)
    (div_nonneg (quart_nn _) (by norm_num))
  rw [div_pow,quart_pow (mul_nonneg hx hy),quart_pow (mul_nonneg ha hb)]
  linarith only [mul_le_mul hl hu hy ha,mul_nonneg hx hy]

lemma norm_floor (hu : 10^5 ≤ u) (ha : exp (-20*u) ≤ a) (hx : a ≤ 10^5*b) :
    exp (-30*u) ≤ b := by
  have he : (10:ℝ)^5 ≤ exp (10*u) :=
    le_trans (by linarith only [hu]) (add_one_le_exp _)
  have hw := mul_le_mul_of_nonneg_right he (exp_pos (-30*u)).le
  rw [← exp_add,show 10*u + -30*u = -20*u by ring] at hw
  linarith only [hw,ha,hx]

omit [Fintype G] [AddCommGroup G] in
lemma live_of_density (h : 0 < density A b) (hb : 0 ≤ b) : A.Nonempty :=
  size_pos.mp (lt_of_not_ge (fun hn =>
    (not_le.mpr h) (div_nonpos_of_nonpos_of_nonneg hn hb)))

namespace Step
variable {J : Step G}
namespace Match
variable {T : Match J}

lemma regular_pair (T : Match J) (hu : 10^5 ≤ u) (ht : T.Decides u)
    (ha : J.Calm A) (hc : J.Calm C)
    (hA : exp (-20*u) ≤ J.ratio A) (hC : exp (-20*u) ≤ J.ratio C)
    (hx : J.ratio A ≤ 10^5*localD T.inner A x)
    (hy : J.ratio C ≤ 10^5*localD T.inner C y) (z : G) :
    joint T.law (piece T.inner A x) (piece T.inner C y) (size T.inner) (test J.f J.old z) ≤
      J.amount * ((1-60*J.save) * weight (piece T.inner A x) (piece T.inner C y) (size T.inner)) := by
  have hx' := norm_floor hu hA hx
  have hy' := norm_floor hu hC hy
  have ha' := (exp_pos _).trans_le hx'
  have hc' := (exp_pos _).trans_le hy'
  rcases ht _ (piece_sub _ _ _) _ (piece_sub _ _ _) hx' hy' z with he|he|he
  · exact he.trans (mul_nonneg J.budget
      (mul_nonneg (by linarith only [J.small]) (weight_nn _ _ _)))
  · exact T.discount ha (live_of_density hc' T.live.le) ha' hx he z
  rw [joint_swap,weight_swap]
  exact T.discount hc (live_of_density ha' T.live.le) hc' hy he z

def bill (T : Match J) (A C : Finset G) (x y : G) :=
  (1-60*J.save)*pot (localD T.inner A x) (localD T.inner C y) +
    35*J.save*weight A C (size J.parent)

lemma per_pair (T : Match J) (hu : 10^5 ≤ u) (ht : T.Decides u)
    (ha : J.Calm A) (hc : J.Calm C)
    (hA : exp (-20*u) ≤ J.ratio A) (hC : exp (-20*u) ≤ J.ratio C)
    (x y z : G) :
    joint T.law (piece T.inner A x) (piece T.inner C y) (size T.inner) (test J.f J.old z) ≤
      J.amount * T.bill A C x y := by
  have hd : weight (piece T.inner A x) (piece T.inner C y) (size T.inner) ≤
      weight A C (size J.parent) / 2 ∨
      J.ratio A ≤ 10^5*localD T.inner A x ∧ J.ratio C ≤ 10^5*localD T.inner C y := by
    by_cases hx : J.ratio A ≤ 10^5*localD T.inner A x
    · by_cases hy : J.ratio C ≤ 10^5*localD T.inner C y
      · exact Or.inr ⟨hx,hy⟩
      left
      rw [weight_swap,weight_swap A C]
      exact pot_small (local_nn _ _ _) (local_nn _ _ _) ((exp_pos _).le.trans hC)
        ((exp_pos _).le.trans hA) (le_of_not_ge hy) (T.upper ha x)
    exact Or.inl (pot_small (local_nn _ _ _) (local_nn _ _ _) ((exp_pos _).le.trans hA)
      ((exp_pos _).le.trans hC) (le_of_not_ge hx) (T.upper hc y))
  rcases hd with he|⟨hx,hy⟩
  · exact (T.plain (piece_sub _ _ _) _ z).trans
      (mul_le_mul_of_nonneg_left (local_discount J.saves.le (weight_nn _ _ _) he) J.budget)
  exact (T.regular_pair hu ht ha hc hA hC hx hy z).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg (by norm_num) J.saves.le) (weight_nn _ _ _))) J.budget)
end Match
end Step

end CZ
end FourTerm
