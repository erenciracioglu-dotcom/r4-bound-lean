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

omit [Fintype G] in
lemma diff_cap (he : 0 ≤ ε) (hs : ε ≤ 1/4) (hp : 1 ≤ p) (hf : Capped f (exp p))
    (h x : G) : |diff f ε h x| ≤ exp (2*p) := by
  have hr : 0 ≤ ref ε := by unfold ref slack; positivity
  have hu : ref ε ≤ 2 := by
    apply le_trans (mul_le_mul (b:=(1+100*(1/4/400))) (d:=(1+1/4))
      (show 1+100*slack ε ≤ 1+100*(1/4/400) by unfold slack; linarith only [hs])
      (by linarith only [hs]) (by positivity) (by norm_num))
    norm_num
  rw [diff,abs_mul,abs_of_nonneg (hf.1 _),two_mul,exp_add]
  apply mul_le_mul _ (hf.2 _) (hf.1 _) (exp_pos _).le
  exact abs_le.mpr ⟨by linarith only [hp,hu,hf.1 x,add_one_le_exp p],
    by linarith only [hr,hf.2 x]⟩

lemma gap (hp : 1 ≤ p) :
    exp (-6*p)+exp (-8*p) ≤ exp (-5*p) := by
  have he := exp_monotone (by linarith only [hp] : -8*p ≤ -6*p)
  have hh := mul_le_mul_of_nonneg_right (show 2 ≤ exp p by
    linarith only [hp,add_one_le_exp p]) (exp_pos (-6*p)).le
  rw [← exp_add,show p+ -6*p = -5*p by ring] at hh
  linarith only [he,hh]

namespace Family
variable (P : Family G ι)

def Approx (p : ℝ) (h : G) (W : G → ℝ) :=
  ∃ z : ι → ℝ, (∀ i, 0 ≤ z i ∧ z i ≤ P.weight i) ∧
    ∀ x, |W x-P.combine h z x| ≤ exp (-10*p)

lemma lower (he : 0 ≤ ε) (hs : ε ≤ 1/4) (hp : 1 ≤ p) (hf : Capped f (exp p))
    (hw : P.Approx p h X)
    (hx : exp (-5*p) ≤ av (fun x => diff f ε h x*X x)) :
    exp (-6*p) ≤ P.sumAt f ε h := by
  obtain ⟨z,hz,ha⟩ := hw
  have ha' : av (fun x => diff f ε h x*X x) -
      av (fun x => diff f ε h x*P.combine h z x) ≤ exp (-8*p) := by
    rw [← av_sub]
    apply av_bound
    intro x
    rw [← mul_sub]
    apply (le_abs_self _).trans
    rw [abs_mul]
    apply le_trans (mul_le_mul (diff_cap he hs hp hf h x) (ha x) (abs_nonneg _) (exp_pos _).le)
    rw [← exp_add]
    exact exp_monotone (by linarith only)
  exact le_trans (by linarith only [gap hp,ha',hx]) (P.dominates (f:=f) (ε:=ε) (h:=h) z hz)

end Family
end DB
end FourTerm
