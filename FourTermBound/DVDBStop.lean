module

public import FourTermBound.DVDBSigned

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

lemma stopping (hb : 0 ≤ b) (hC : C.Nonempty) (hd : b/size A ≤ D)
    (hf : DC.Capped f E) (hg : DC.Capped g E) (hc : 1/2 ≤ c) (hc' : c ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1/100) (hp : 1+50*t ≤ β) (hp' : β ≤ 2)
    (hm : μ.mean f ≤ (1+t)*μ.mean g)
    (hx : (D*E+2*E)*μ.mean (Outside A C b c t) ≤ t*μ.mean g) :
    μ.mean (fun x => localWeight A C b x * signed f g β x) ≤ 0 := by
  have he : 0 ≤ β := by linarith only [ht,hp]
  have hw := μ.mono (f:=fun x => localWeight A C b x * signed f g β x)
    (g:=fun x => (c+4*t)*f x - (c-4*t)*β*g x + (D*E+2*E)*Outside A C b c t x)
    (by
      intro x
      rw [signed,mul_assoc (c-4*t)]
      apply le_trans (charge (weight_cap hb hC x).1 ((weight_cap hb hC x).2.trans hd)
        (hf.1 x) (hf.2 x) hc hc' ht (mul_nonneg he (hg.1 x)))
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (add_le_add le_rfl (mul_le_mul hp' (hg.2 _) (hg.1 _) (by norm_num))) (flag_nn _)))
  rw [CZ.Law.add,CZ.Law.sub,CZ.Law.left,CZ.Law.left,CZ.Law.left] at hw
  linarith only [hw,hx,mul_le_mul_of_nonneg_right (absorb hc ht ht' hp) (μ.nonneg hg.1),
    mul_le_mul_of_nonneg_left hm (show 0 ≤ c+4*t by linarith)]

lemma tail (hu : 10^5 ≤ u) (ht : 0 < t) (h : 1/t ≤ u)
    (hn : 200*u ≤ n) :
    (exp (30*u)*exp u+2*exp u)*(4*(1/2)^n+3*exp (-100*u)) ≤ t * exp (-10*u) := by
  have he : exp (30*u)*exp u+2*exp u ≤ 3*exp (31*u) := by
    rw [← exp_add,show 30*u+u=31*u by ring]
    linarith only [exp_monotone (by linarith only [hu] : u ≤ 31*u)]
  have hh : 4*(1/2)^n+3*exp (-100*u) ≤ 7*exp (-100*u) := by
    linarith only [half_tail hn]
  apply le_trans (mul_le_mul he hh (by positivity) (by positivity))
  apply le_trans _ (mul_le_mul_of_nonneg_right (exp_low ht h) (exp_pos _).le)
  rw [mul_mul_mul_comm,← exp_add,← exp_add]
  have hc : 3*7 ≤ exp (58*u) := by linarith only [add_one_le_exp (58*u),hu]
  apply le_trans (mul_le_mul_of_nonneg_right hc (exp_pos _).le)
  rw [← exp_add]
  exact exp_monotone (by linarith only)

lemma usual (h : Usual A C U b c t n) (hu : U.Nonempty)
    (hμ : μ.Near U (exp (-100*u))) (ha : A.Nonempty) (hC : C.Nonempty)
    (hb : 0 < b) (hd : b/size A ≤ exp (30*u)) (hf : DC.Capped f (exp u))
    (hg : DC.Capped g (exp u)) (hc : 1/2 ≤ c) (hc' : c ≤ 1)
    (ht : Tune L u ρ t m k n) (hp : 1+50*t ≤ β) (hp' : β ≤ 2)
    (hm : μ.pair.mean f ≤ (1+t)*μ.pair.mean g)
    (hl : exp (-10*u) ≤ μ.pair.mean g) :
    joint μ.pair A C b (signed f g β) ≤ 0 := by
  rw [joint_normal μ.pair ha hC hb]
  apply mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (div_nonneg (size_nonneg _) hb.le) (div_nonneg (size_nonneg _) hb.le))
  apply stopping hb.le hC hd hf hg hc hc' ht.margin.pos.le ht.small hp hp' hm
  exact (mul_le_mul_of_nonneg_left (h.pair hu hμ) (by positivity)).trans
    ((tail ht.high ht.margin.pos ht.room ht.power).trans (mul_le_mul_of_nonneg_left hl ht.margin.pos.le))
end DB
end FourTerm
