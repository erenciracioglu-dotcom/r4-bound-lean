module

public import FourTermBound.DVDBLevel

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DB
open CZ
open ShiftRoth
set_option exponentiation.threshold 4096
variable {G : Type} [Fintype G] [AddCommGroup G]
variable {Γ Λ : Finset (CharG G)} {a L b r u w K p : ℝ}
variable {A C U P : Finset G} {m n : ℕ}

variable {x y : G}

variable {η R η' : ℝ} {f : G → ℝ}

variable {μ : CZ.Law G} {t c τ : ℝ}

variable {β D E : ℝ}

variable {F : G → ℝ} {V W B : Finset G}

variable {z s : G}

variable {β' q : ℝ} {Q : Finset G}

open ShiftRoth.Pair.Optimize
local notation "av" => ShiftRoth.avg
variable {h d M : ℝ}

variable {ρ κ σ θ : ℝ}

variable {H R' : ℝ}

variable {k : ℕ} {δ : ℝ}

variable {b' v : ℝ}

open ShiftRoth.Pair.Optimize.Levels

variable {g : G → ℝ}
namespace Level
variable {J : Level G}

namespace Match
variable {T : Match J}

lemma backed (T : Match J) (ha : A ⊆ T.inner) (h : J.Active T.inner T.larger T.law T.q V d)
    (hc : ReturnedCost T.larger V A C (size T.inner) w) (z : G)
    (he : exp (J.fee*d) ≤ 1+J.save) (hw : 0 ≤ w) :
    joint T.law A C (size T.inner) (test (signed J.f J.g J.old) 0 z) ≤
      J.amount * ((1+4*J.save)*w * weight A C (size T.inner)) := by
  have hg := adjusted h.choice.child (mul_nonneg J.budget (exp_pos _).le)
    (h.cover.sub ha) T.bigger_live h.choice.live h.stable T.nonneg
    J.positive T.shift J.nn J.base_nn T.live hc z
  have hh := fee_inflate J.saves.le J.small T.nonneg
    (div_nonneg (size_nonneg _) T.live.le) (exp_pos _).le T.shiftCost T.innerCost he
  apply hg.trans
  linarith only [mul_le_mul_of_nonneg_right hh
    (mul_nonneg J.budget (mul_nonneg hw (weight_nn A C (size T.inner))))]

lemma plain (T : Match J) (ha : A ⊆ T.inner) (C : Finset G) (z : G) :
    joint T.law A C (size T.inner) (test (signed J.f J.g J.old) 0 z) ≤
      J.amount * ((1+4*J.save) * weight A C (size T.inner)) := by
  rcases A.eq_empty_or_nonempty with hA|hA
  · subst A; simp [joint_eq,CZ.total,weight,pot,density,size]
  rcases C.eq_empty_or_nonempty with hC|hC
  · subst C; simp [joint_eq,CZ.total,weight,pot,density,size]
  obtain ⟨V,hV⟩ := T.standard
  have hh := cost_one (hV.cover.sub ha) hV.choice.live hA hC T.live T.bigger
  have he : exp (J.fee*0) ≤ 1+J.save := by
    rw [mul_zero,exp_zero]; exact le_add_of_nonneg_right J.saves.le
  simpa only [mul_one] using T.backed ha hV hh z he zero_le_one

lemma discount (T : Match J) (ha : J.Calm A) (hc : C.Nonempty)
    (hx : 0 < localD T.inner A x) (hd : J.ratio A ≤ 10^5*localD T.inner A x)
    (hs : T.Improved (piece T.inner A x)) (z : G) :
    joint T.law (piece T.inner A x) C (size T.inner) (test (signed J.f J.g J.old) 0 z) ≤
      J.amount * ((1-60*J.save) * weight (piece T.inner A x) C (size T.inner)) := by
  obtain ⟨V,d,hv,he,hw⟩ := T.improved_cost ha hc hx hd hs
  have hm : 1 ≤ (T.m:ℝ) := by exact_mod_cast T.copies
  have hh := (div_le_one (by positivity : 0 < (400:ℝ)*T.m)).mpr
    (show (1:ℝ) ≤ 400*T.m by linarith only [hm])
  have hh' : 0 ≤ 1 - 1/(10^18:ℝ)*(1/(400*T.m))/4 := by linarith only [hh]
  apply (T.backed (piece_sub _ _ _) hv hw z he hh').trans
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (strict_discount J.saves.le J.small le_rfl hh' (sub_le_sub_left T.enough 1))
    (weight_nn _ _ _)) J.budget
end Match
end Level

namespace Level
variable {J : Level G}
namespace Match
variable {T : Match J}

lemma regular_pair (T : Match J) (hu : 10^5 ≤ u) (ht : T.Decides u)
    (ha : J.Calm A) (hc : J.Calm C)
    (hA : exp (-20*u) ≤ J.ratio A) (hC : exp (-20*u) ≤ J.ratio C)
    (hx : J.ratio A ≤ 10^5*localD T.inner A x)
    (hy : J.ratio C ≤ 10^5*localD T.inner C y) (z : G) :
    joint T.law (piece T.inner A x) (piece T.inner C y) (size T.inner) (test (signed J.f J.g J.old) 0 z) ≤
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
    joint T.law (piece T.inner A x) (piece T.inner C y) (size T.inner) (test (signed J.f J.g J.old) 0 z) ≤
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
end Level

namespace Level
variable {J : Level G}

namespace Match
variable {T : Match J}

lemma inner_mean (T : Match J) (ha : A ⊆ J.parent) (hA : A.Nonempty) :
    av T.pad (fun x => quart (localD T.inner A x)) ≤ quart (J.ratio A) := by
  apply avg_quart T.pad_live (fun _ _ => local_nn _ _ _) (J.ratio_pos hA)
  rw [avg_local (T.cover.sub ha) T.picked.live]
  exact density_anti _ J.parent_pos T.large

lemma avg_bill (T : Match J) (ha : A ⊆ J.parent) (hc : C ⊆ J.parent)
    (hA : A.Nonempty) (hC : C.Nonempty) :
    av T.pad (fun x => av T.pad (T.bill A C x)) ≤
      (1-25*J.save)*weight A C (size J.parent) := by
  have hx : av T.pad (fun x => av T.pad (fun y =>
      pot (localD T.inner A x) (localD T.inner C y))) ≤ weight A C (size J.parent) := by
    simp only [pot,mul_avg,avg_mul,weight]
    exact mul_le_mul (T.inner_mean ha hA) (T.inner_mean hc hC)
      (avg_nonneg (fun _ _ => quart_nn _)) (quart_nn _)
  have hg := mul_le_mul_of_nonneg_left hx (show 0 ≤ 1-60*J.save by linarith only [J.small])
  unfold bill
  simp only [avg_add,mul_avg,avg_const T.pad_live]
  linarith only [hg]

lemma wins (T : Match J) (hu : 10^5 ≤ u) (ht : T.Decides u)
    (h₁ : A ⊆ J.parent) (h₂ : C ⊆ J.parent)
    (ha : J.Calm A) (hc : J.Calm C)
    (hA : exp (-20*u) ≤ J.ratio A) (hC : exp (-20*u) ≤ J.ratio C) : J.Goal A C := by
  have hA' := live_of_density ((exp_pos _).trans_le hA) J.parent_pos.le
  have hC' := live_of_density ((exp_pos _).trans_le hC) J.parent_pos.le
  intro z
  have ho := T.overlap
  have he := avg_mono (s:=T.pad) (fun x _ => avg_mono (s:=T.pad) (fun y _ =>
    T.per_pair hu ht ha hc hA hC x y (z+(x+y))))
  simp only [mul_avg] at he
  apply le_of_mul_le_mul_left _ (show 0 < CZ.overlap T.law T.inner by linarith only [ho,J.small])
  rw [matching (T.cover.sub h₁) (T.cover.sub h₂) _ T.law T.pad_live]
  simp only [test_move]
  apply le_trans (mul_le_mul_of_nonneg_left (he.trans
    (mul_le_mul_of_nonneg_left (T.avg_bill h₁ h₂ hA' hC') J.budget)) (sq_nonneg _))
  have hg := outer_discount J.saves.le J.small
    (div_nonneg (size_nonneg _) J.parent_pos.le) T.outerCost ho
  unfold target
  linarith only [mul_le_mul_of_nonneg_right hg
    (mul_nonneg J.budget (weight_nn A C (size J.parent)))]

theorem contract (T : Match J) (hu : 10^5 ≤ u) (ht : T.Decides u)
    (hf : ∀ x, J.f x ≤ exp u) (hb : exp (-9*u) ≤ J.target) :
    Child J.parent (signed J.f J.g J.old) 0 J.target := by
  apply J.inherit_calm
  intro A ha C hc _ _ h₁ h₂
  by_cases hA : exp (-20*u) ≤ J.ratio A
  · by_cases hC : exp (-20*u) ≤ J.ratio C
    · exact T.wins hu ht ha hc h₁ h₂ hA hC
    exact goal_swap (J.stop hf hb hc ha (le_of_not_ge hC))
  exact J.stop hf hb ha hc (le_of_not_ge hA)
end Match
end Level
end DB
end FourTerm
