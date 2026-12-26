module

public import FourTermBound.DVDBFamily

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

variable {ι : Type} [Fintype ι] {h : G}

omit [AddCommGroup G] in
lemma combine_most {P Q R : G → Prop} (hh : Most a P) (hh' : Most b Q)
    (h : ∀ x, P x → Q x → R x) (hp : a+b ≤ p) :
    Most p R := by
  apply le_trans _ ((add_le_add hh hh').trans hp)
  rw [← av_add]
  apply av_mono
  intro x
  by_cases hx : P x
  · by_cases hq : Q x
    · simp [DC.bad,hx,hq,h x hx hq]
    by_cases hr : R x <;> simp [DC.bad,hx,hq,hr]
  by_cases hq : Q x <;> by_cases hr : R x <;> simp [DC.bad,hx,hq,hr]

lemma small_tail (hp : 1 ≤ p) : exp (-2*p)+exp (-2*p) ≤ exp (-p) := by
  rw [← two_mul]
  apply le_trans (mul_le_mul_of_nonneg_right (show 2 ≤ exp p by
    linarith only [hp,add_one_le_exp p]) (exp_pos _).le)
  rw [← exp_add]
  exact exp_monotone (by linarith only)

namespace Family
variable (P : Family G ι)

lemma tail (hv : 16*p ≤ v) (hc : P.cost ≤ exp (v/2))
    (hz : ∀ i, versus f ε (P.left i) (P.right i) ≤ exp (-v)) :
    Most (exp (-2*p)) (fun h => P.sumAt f ε h < exp (-6*p)) := by
  unfold Most
  apply le_of_mul_le_mul_right _ (exp_pos (-6*p))
  rw [← av_right]
  apply le_trans (b:=av (P.sumAt f ε))
  · apply av_mono
    intro h
    by_cases hh : P.sumAt f ε h < exp (-6*p)
    · simp only [DC.bad,hh,ite_true,zero_mul]
      exact P.nonneg f ε h
    simp only [DC.bad,hh,ite_false,one_mul]
    exact le_of_not_gt hh
  apply le_trans ((P.weighted hz).trans (mul_le_mul_of_nonneg_right hc (exp_pos _).le))
  rw [← exp_add,← exp_add]
  exact exp_monotone (by linarith only [hv])

end Family
end DB
end FourTerm
