module

public import FourTermBound.DVDBFocusStep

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
open DC
variable {d M : ℝ}

variable {ρ κ σ θ : ℝ}

variable {H R' : ℝ}

variable {k : ℕ} {δ : ℝ}

variable {b' v : ℝ}

open ShiftRoth.Pair.Optimize.Levels

variable {g : G → ℝ}

variable {S : Scheme} {X Y Z : G → ℝ} {ε : ℝ}

namespace Focus

lemma lifted_compared (hc : Checks p L (signed f g 1))
    (hg : ∀ x, 0 ≤ g x) (ht : 0 ≤ t) (u : ℝ) : Compared p L t f (lifted g u) := by
  intro Γ K w hk hd hp z
  apply le_trans _ (hc Γ K w hk hd hp z)
  apply av_mono
  intro x
  apply mul_le_mul_of_nonneg_right _ ((CZ.torus hk w hp).cap.1 _)
  rw [signed,signed,one_mul,lifted]
  apply sub_le_sub_left
  exact (le_add_of_nonneg_right (exp_pos _).le).trans
    (le_mul_of_one_le_left (add_nonneg (hg _) (exp_pos _).le) (by linarith only [ht]))

theorem variable_cut (S : Scheme) (hf : Capped f (exp S.v))
    (hc : Checks S.p S.L (signed f g 1)) (hg : Capped g 2)
    (hx : Capped X 1) (hy : Capped Y 1) :
    av (fun y => av fun x => X x*Y y*signed f g (1+100*S.t) (x+y)) ≤ exp (-2*S.v) := by
  obtain ⟨h₁,h₂⟩ := lifted_cap hg S.tune.high
  have hw := Focus.cut S hf (Focus.lifted_compared hc hg.1 S.tune.margin.pos.le S.u) h₁ h₂ X Y hx hy
  have hh : 1+100*S.t ≤ 2 := by linarith only [S.tune.small]
  apply le_trans (av_mono (fun y => av_mono
    (fun x => remove_floor (f:=f) (g:=g) (u:=S.u) hx hy hh x y)))
  simp only [av_add,av_const]
  exact (add_le_add hw le_rfl).trans (doubled_error S.low S.mild)

lemma positive_part (S : Scheme) (hf : Capped f (exp S.v))
    (hc : Checks S.p S.L (signed f g 1)) (hg : Capped g 2)
    (hx : Capped X (exp S.v)) :
    excess (signed f g (1+100*S.t)) X ≤ exp (-S.v) := by
  obtain ⟨Y,hy,he⟩ := selected (signed f g (1+100*S.t)) X S.v
  have hs : Capped (fun x => exp (-S.v)*X x) 1 := DC.shrink hx
  apply le_of_mul_le_mul_left _ (exp_pos (-S.v))
  rw [he,← exp_add,show -S.v + -S.v = -2*S.v by ring]
  exact Focus.variable_cut S hf hc hg hs hy

lemma shift_price (ht : 0 < t) (ht' : t ≤ 1/100)
    (ha : 10^8*(CZ.factor (2*copiesCount t))^5 ≤ a) (hv : 1 ≤ v)
    (hf : Capped f (exp v)) (hg : Capped g 2)
    (hc : Checks (DC.price a v) (CZ.factor (2*copiesCount t)*v) (signed f g 1))
    (hx : Capped X (exp v)) : excess (signed f g (1+100*t)) X ≤ exp (-v) := by
  let m := 2*copiesCount t
  have h : Batch t v (CZ.factor m*v) m (copiesCount t) :=
    ⟨ht,ht',hv,rfl,rfl,rfl⟩
  have hp : 4*toll (CZ.factor m*v) (√(CZ.factor m*v)) ≤ DC.price a v := h.fee_ceiling ha
  exact Focus.positive_part (f:=f) (g:=g) (X:=X) (h.instanceOf hp) hf hc hg hx
end Focus
end DB
end FourTerm
