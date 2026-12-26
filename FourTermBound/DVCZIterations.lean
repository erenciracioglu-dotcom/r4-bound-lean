module

public import FourTermBound.DVCZLevels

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

variable {H R' : ℝ}

variable {k : ℕ} {δ : ℝ}

variable {b' v : ℝ} {J : Step G}

open ShiftRoth.Pair.Optimize.Levels

namespace Scheme
variable {S : Scheme} {i j : ℕ}

theorem iterate (S : Scheme) (hf : DC.Capped f (exp S.v))
    (hc : DC.Compared S.p b (4*exp (-S.p)) f) (hb : b ≤ 1+S.t/2)
    (j : ℕ) (hs : S.stage Γ R i) (hi : (i:ℝ)+j ≤ S.L) :
    Child (ball Γ R) f (S.base i) (S.amount j (size Γ)) := by
  have plain {Γ : Finset (CharG G)} {R : ℝ} {i : ℕ}
      (hs : S.stage Γ R i) : Child (ball Γ R) f (S.base i) (exp S.v) :=
    child_trivial (ball_ne _ hs.1.pos.le) hf.2 (exp_pos _).le (S.old_pos _).le
  induction j generalizing Γ R i with
  | zero =>
    apply (plain hs).mono le_rfl
    apply exp_monotone
    push_cast
    linarith only [mul_nonneg S.rank (size_nonneg Γ)]
  | succ j ih =>
    push_cast at hi
    have hi' : (i:ℝ) ≤ S.L := by linarith only [hi,Nat.cast_nonneg (α:=ℝ) j]
    have hj : (j:ℝ)+1 ≤ S.L := by linarith only [hi,Nat.cast_nonneg (α:=ℝ) i]
    by_cases hd : size Γ ≤ S.L^3
    · let J := level hs j hf.1
      have hn : Continuation J Γ R S.a S.L S.H S.ρ := by
        intro Λ s hh hp
        have he : ((i+1:ℕ):ℝ)+j ≤ S.L := by push_cast; linarith only [hi]
        exact (ih (hs.continue hh hp) he).mono le_rfl (S.rank_fee j Γ Λ)
      have hF : Fit J Γ R S.a S.L S.H S.ρ S.m :=
        ⟨rfl,rfl,(S.shift _).le,S.light,S.peak,hn⟩
      have hx := advance S.span hF (hs.1.reg hd) hd (hs.reach hi')
        S.tune (S.old_ge hi') (S.old_le i) (fun z => (hf.2 z).trans (exp_monotone S.mild))
        (S.budget_low (by linarith only [hj] : (j:ℝ) ≤ S.L) (size_nonneg Γ))
        S.price S.up S.room hc hb
      exact hx.mono le_rfl (S.amount_step j _)
    apply (plain hs).mono le_rfl
    exact S.rank_stop (by push_cast; exact hj) (le_of_not_ge hd)

lemma whole (G : Type) [Fintype G] [AddCommGroup G] (r : ℝ) :
    ball (∅ : Finset (CharG G)) r = univ := by
  ext x
  simp [mem_ball,smallAt]

lemma begin_stage (S : Scheme) (G : Type) [Fintype G] [AddCommGroup G] :
    S.stage (∅ : Finset (CharG G)) 1 0 := by
  refine ⟨⟨zero_lt_one,le_rfl,fun _ => ⟨zero_lt_one,le_rfl,?_⟩⟩,by simp [Paid]⟩
  rw [whole,whole]
  exact le_mul_of_one_le_left (size_nonneg _) (le_add_of_nonneg_right S.span.pos.le)

lemma final_budget (S : Scheme) :
    S.amount ⌊S.L⌋₊ 0 ≤ exp (-4*S.v) := by
  have hp := Nat.lt_floor_add_one S.L
  have he : S.L ≤ 2*(⌊S.L⌋₊:ℝ) := by linarith only [hp,S.span.scale.large]
  apply exp_monotone
  linarith only [S.finish,mul_le_mul_of_nonneg_left he S.rate]

theorem indicators (S : Scheme) (hf : DC.Capped f (exp S.v))
    (hc : DC.Compared S.p b (4*exp (-S.p)) f) (hb : b ≤ 1+S.t/2) :
    Child univ f (1+100*S.t) (exp (-4*S.v)) := by
  have hg := S.iterate hf hc hb ⌊S.L⌋₊ (S.begin_stage G)
    (by simpa only [Nat.cast_zero,zero_add] using Nat.floor_le S.span.scale.lp.le)
  simp only [whole,base,Nat.cast_zero,neg_zero,zero_mul,exp_zero,mul_one,size,card_empty] at hg
  exact hg.mono le_rfl S.final_budget
end Scheme

end CZ
end FourTerm
