module

public import FourTermBound.DVCZBoundedPeak
public import FourTermBound.DVCZInflation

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

namespace Step
variable {J : Step G}

namespace Match
variable {T : Match J}

lemma backed (T : Match J) (ha : A ⊆ T.inner) (h : J.Active T.inner T.larger T.law T.q V d)
    (hc : ReturnedCost T.larger V A C (size T.inner) w) (z : G)
    (he : exp (J.fee*d) ≤ 1+J.save) (hw : 0 ≤ w) :
    joint T.law A C (size T.inner) (test J.f J.old z) ≤
      J.amount * ((1+4*J.save)*w * weight A C (size T.inner)) := by
  have hg := h.choice.child.returned (mul_nonneg J.budget (exp_pos _).le)
    (h.cover.sub ha) T.bigger_live h.choice.live h.stable T.nonneg
    J.positive T.shift J.nn T.live hc z
  have hh := fee_inflate J.saves.le J.small T.nonneg
    (div_nonneg (size_nonneg _) T.live.le) (exp_pos _).le T.shiftCost T.innerCost he
  apply hg.trans
  linarith only [mul_le_mul_of_nonneg_right hh
    (mul_nonneg J.budget (mul_nonneg hw (weight_nn A C (size T.inner))))]

lemma plain (T : Match J) (ha : A ⊆ T.inner) (C : Finset G) (z : G) :
    joint T.law A C (size T.inner) (test J.f J.old z) ≤
      J.amount * ((1+4*J.save) * weight A C (size T.inner)) := by
  rcases A.eq_empty_or_nonempty with hA|hA
  · subst A; simp [joint_eq,total,weight,pot,density,size]
  rcases C.eq_empty_or_nonempty with hC|hC
  · subst C; simp [joint_eq,total,weight,pot,density,size]
  obtain ⟨V,hV⟩ := T.standard
  have hh := cost_one (hV.cover.sub ha) hV.choice.live hA hC T.live T.bigger
  have he : exp (J.fee*0) ≤ 1+J.save := by
    rw [mul_zero,exp_zero]; exact le_add_of_nonneg_right J.saves.le
  simpa only [mul_one] using T.backed ha hV hh z he zero_le_one

lemma discount (T : Match J) (ha : J.Calm A) (hc : C.Nonempty)
    (hx : 0 < localD T.inner A x) (hd : J.ratio A ≤ 10^5*localD T.inner A x)
    (hs : T.Improved (piece T.inner A x)) (z : G) :
    joint T.law (piece T.inner A x) C (size T.inner) (test J.f J.old z) ≤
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
end Step

end CZ
end FourTerm
