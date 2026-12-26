module

public import FourTermBound.DVDBStop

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

def Compared (p t : ℝ) (f g : G → ℝ) :=
  DC.Compared p 0 (4*exp (-p)) (signed f g (1+t/2))

omit [AddCommGroup G] in
lemma floor_mean (μ : CZ.Law G) (hg : ∀ x, b ≤ g x) : b ≤ μ.mean g :=
  (μ.const _).symm.le.trans (μ.mono hg)

lemma compare_at (Wn : Window Γ a L H ρ R w r m)
    (hr : Reach a L R) (ht : Tune L u ρ t m k n)
    (hp : 4*toll L a ≤ p) (hs : 2/t ≤ u)
    (hc : Compared p t f g) (hg : ∀ x, exp (-10*u) ≤ g x) (z : G) :
    (noise Γ H r).pair.mean (moved f z) ≤
      (1+t)*(noise Γ H r).pair.mean (moved g z) := by
  have hh : 12*u ≤ L := by
    have hl := div_le_self Wn.span.scale.lp.le Wn.span.mo
    linarith only [ht.high,ht.density,hl]
  have hx := sample_pair (div_nonneg (sq_nonneg H) Wn.reg.pos.le)
    (r-r/H) (Wn.price hr hp) hc z
  rw [zero_add] at hx
  have hy := hx.trans (Wn.exp_error hr hp hh)
  have he := exp_low (show 0 < t/2 by have := ht.margin.pos; positivity)
    (show 1/(t/2) ≤ u by rw [div_div_eq_mul_div,one_mul]; exact hs)
  have hl := floor_mean (noise Γ H r).pair (g:=moved g z) (fun _ => hg _)
  have hz := mul_le_mul he hl (exp_pos _).le (by have := ht.margin.pos; positivity)
  rw [← exp_add] at hz
  have hw := (exp_monotone (by linarith only [ht.high] : -12*u ≤ -u + -10*u)).trans hz
  rw [← neg_mul] at hy
  change (noise Γ H r).pair.mean (fun x =>
    moved f z x - (1+t/2)*moved g z x) ≤ exp (-12*u) at hy
  rw [CZ.Law.sub,CZ.Law.left] at hy
  linarith only [hy,hw]
end DB
end FourTerm
