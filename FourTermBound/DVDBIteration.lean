module

public import FourTermBound.DVDBAdvance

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

variable {S : Scheme} {i j : ℕ}
def level (h : S.stage Γ R i) (j : ℕ) (hf : ∀ z, 0 ≤ f z) (hg : ∀ z, 0 ≤ g z) : Level G where
  parent := ball Γ R
  f := f
  g := g
  base_nn := hg
  old := S.base i
  next := S.base (i+1)
  amount := S.amount j (size Γ)
  limit := S.κ
  fee := S.σ
  save := S.ρ
  present := ball_ne _ h.1.pos.le
  nn := hf
  positive := (S.old_pos _).le
  drop := S.descend _
  budget := (exp_pos _).le
  base := S.nonneg
  pays := S.rank
  cheap := S.cheap
  saves := S.span.pos
  small := S.span.tiny

theorem iterate (S : Scheme) (hf : DC.Capped f (exp S.v))
    (hc : Compared S.p S.t f g) (hg : DC.Capped g (exp S.u)) (hl : ∀ x, exp (-10*S.u) ≤ g x)
    (j : ℕ) (hs : S.stage Γ R i) (hi : (i:ℝ)+j ≤ S.L) :
    Child (ball Γ R) (signed f g (S.base i)) 0 (S.amount j (size Γ)) := by
  have plain {Γ : Finset (CharG G)} {R : ℝ} {i : ℕ}
      (hs : S.stage Γ R i) : Child (ball Γ R) (signed f g (S.base i)) 0 (exp S.v) :=
    start (ball_ne _ hs.1.pos.le) hf.2 (exp_pos _).le (S.old_pos _).le hg.1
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
    · let J := level hs j hf.1 hg.1
      have hn : Further J Γ R S.a S.L S.H S.ρ := by
        intro Λ s hh hp
        have he : ((i+1:ℕ):ℝ)+j ≤ S.L := by push_cast; linarith only [hi]
        exact (ih (hs.continue hh hp) he).mono le_rfl (S.rank_fee j Γ Λ)
      have hF : Permits J Γ R S.a S.L S.H S.ρ S.m :=
        ⟨rfl,rfl,(S.shift _).le,S.light,S.peak,hn⟩
      have hx := advance S.span hF (hs.1.reg hd) hd (hs.reach hi')
        S.tune (S.old_ge hi') (S.old_le i) ⟨hf.1,fun z => (hf.2 z).trans (exp_monotone S.mild)⟩
        (S.budget_low (by linarith only [hj] : (j:ℝ) ≤ S.L) (size_nonneg Γ))
        S.price S.up S.room hc hg hl
      exact hx.mono le_rfl (S.amount_step j _)
    apply (plain hs).mono le_rfl
    exact S.rank_stop (by push_cast; exact hj) (le_of_not_ge hd)
theorem indicators (S : Scheme) (hf : DC.Capped f (exp S.v))
    (hc : Compared S.p S.t f g) (hg : DC.Capped g (exp S.u)) (hl : ∀ x, exp (-10*S.u) ≤ g x) :
    Child univ (signed f g (1+100*S.t)) 0 (exp (-4*S.v)) := by
  have hg := iterate S hf hc hg hl ⌊S.L⌋₊ (S.begin_stage G)
    (by simpa only [Nat.cast_zero,zero_add] using Nat.floor_le S.span.scale.lp.le)
  simp only [Scheme.whole,Scheme.base,Nat.cast_zero,neg_zero,zero_mul,exp_zero,mul_one,size,card_empty] at hg
  exact hg.mono le_rfl S.final_budget

theorem cut (S : Scheme) (hf : DC.Capped f (exp S.v))
    (hc : Compared S.p S.t f g) (hg : DC.Capped g (exp S.u)) (hl : ∀ x, exp (-10*S.u) ≤ g x) :
    DC.CutAt 0 S.v (signed f g (1+100*S.t)) := CZ.cut (indicators S hf hc hg hl)
end DB
end FourTerm
