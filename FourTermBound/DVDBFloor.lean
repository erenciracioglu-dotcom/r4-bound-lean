module

public import FourTermBound.DVDBIteration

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
variable {h d M : ℝ}

variable {ρ κ σ θ : ℝ}

variable {H R' : ℝ}

variable {k : ℕ} {δ : ℝ}

variable {b' v : ℝ}

open ShiftRoth.Pair.Optimize.Levels

variable {g : G → ℝ}

variable {S : Scheme} {X Y Z : G → ℝ} {ε : ℝ}

def lifted (g : G → ℝ) (u : ℝ) (x : G) := g x + exp (-10*u)

lemma lifted_compared (hc : DC.Compared p 0 (4*exp (-p)) (signed f g 1))
    (hg : ∀ x, 0 ≤ g x) (ht : 0 ≤ t) (u : ℝ) : DB.Compared p t f (lifted g u) := by
  intro T hT
  apply le_trans _ (hc T hT)
  apply av_mono
  intro x
  apply mul_le_mul_of_nonneg_right _ (hT.cap.1 _)
  rw [signed,signed,one_mul,lifted]
  apply sub_le_sub_left
  exact (le_add_of_nonneg_right (exp_pos _).le).trans
    (le_mul_of_one_le_left (add_nonneg (hg _) (exp_pos _).le) (by linarith only [ht]))

omit [Fintype G] [AddCommGroup G] in
lemma lifted_cap (hg : Capped g 2) (hu : 10^5 ≤ u) :
    Capped (lifted g u) (exp u) ∧ ∀ x, exp (-10*u) ≤ lifted g u x := by
  have hh := exp_le_one_iff.mpr (by linarith only [hu] : -10*u ≤ 0)
  refine ⟨⟨fun x => add_nonneg (hg.1 _) (exp_pos _).le,fun x => ?_⟩,
    fun x => le_add_of_nonneg_left (hg.1 x)⟩
  unfold lifted
  linarith only [hh,hu,hg.2 x,add_one_le_exp u]

omit [Fintype G] in
lemma remove_floor (hx : Capped X 1) (hy : Capped Y 1) (hb : β ≤ 2)
    (x y : G) :
    X x*Y y*signed f g β (x+y) ≤
      X x*Y y*(signed f (lifted g u) β (x+y)-0) + 2*exp (-10*u) := by
  have he : X x*Y y*β ≤ 2 := by
    have h₁ := mul_nonneg (hx.1 x) (hy.1 y)
    have h₂ := (mul_le_of_le_one_right (hx.1 x) (hy.2 y)).trans (hx.2 x)
    linarith only [h₂,mul_le_mul_of_nonneg_left hb h₁]
  unfold signed lifted
  linarith only [mul_le_mul_of_nonneg_right he (exp_pos (-10*u)).le]

lemma doubled_error (hv : 1 ≤ v) (hu : v ≤ u) :
    exp (-4*v) + 2*exp (-10*u) ≤ exp (-2*v) := by
  have hh := exp_monotone (show -10*u ≤ -4*v by linarith only [hu,hv])
  apply le_trans (show exp (-4*v)+2*exp (-10*u) ≤ exp (2*v)*exp (-4*v) from ?_)
  · rw [← exp_add]; exact exp_monotone (by linarith only)
  have he : 3 ≤ exp (2*v) := by linarith only [hv,add_one_le_exp (2*v)]
  linarith only [hh,mul_le_mul_of_nonneg_right he (exp_pos (-4*v)).le]

theorem variable_cut (S : Scheme) (hf : Capped f (exp S.v))
    (hc : DC.Compared S.p 0 (4*exp (-S.p)) (signed f g 1)) (hg : Capped g 2)
    (hx : Capped X 1) (hy : Capped Y 1) :
    av (fun y => av fun x => X x*Y y*signed f g (1+100*S.t) (x+y)) ≤ exp (-2*S.v) := by
  obtain ⟨h₁,h₂⟩ := lifted_cap hg S.tune.high
  have hw := DB.cut S hf (lifted_compared hc hg.1 S.tune.margin.pos.le S.u) h₁ h₂ X Y hx hy
  have hh : 1+100*S.t ≤ 2 := by linarith only [S.tune.small]
  apply le_trans (av_mono (fun y => av_mono
    (fun x => remove_floor (f:=f) (g:=g) (u:=S.u) hx hy hh x y)))
  simp only [av_add,av_const]
  exact (add_le_add hw le_rfl).trans (doubled_error S.low S.mild)
end DB
end FourTerm
